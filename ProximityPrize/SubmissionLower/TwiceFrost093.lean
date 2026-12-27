-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceFrost092
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPrimitive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
open Raw
theorem capture (hr : Prime R) (hf : Z₁ ≠ 0) (hd : R ∣ toE Z₁) :
    ∃ H, H ∣ Z₁ ∧ Prime H ∧ R ∣ toE H := by
  induction Z₁ using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hf rfl)
  | h₂ a ha => exact False.elim (hr.not_isUnit (isUnit_of_dvd_unit hd (ha.map toE)))
  | h₃ a p ha hp ih =>
    rw [map_mul] at hd
    rcases hr.dvd_or_dvd hd with he | he
    · exact ⟨p,dvd_mul_right ..,hp,he⟩
    obtain ⟨Q,hQ,hq,hx⟩ := ih ha he
    exact ⟨Q,hQ.trans (dvd_mul_left ..),hq,hx⟩
theorem factor_short (hF : (flip Z₁).natDegree ≤ 600000000)
    (ht : Z₁.totalDegree ≤ 500) : ShortEq k (toE Z₁) := by
  refine ⟨Z₁,1500,668252000,⟨?_,?_⟩,by decide,rfl⟩
  · intro m hm
    have h := flip_bound.mp hF m
    have hd : m.degree ≤ 500 := (le_totalDegree hm).trans ht
    omega
  · intro m hm
    have hd : m.degree ≤ 500 := (le_totalDegree hm).trans ht
    rw [index_sum]
    change m.degree + (m 1 + 2*m 2) ≤ 1500
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd ⊢
    omega
theorem prime_scale (hr : Prime R) (hf : Z₁ ≠ 0) (hd : R ∣ toE Z₁)
    (hF : (flip Z₁).natDegree ≤ 600000000) (ht : Z₁.totalDegree ≤ 500) :
    ∃ a : E, a ≠ 0 ∧ ShortEq k (C a * R) := by
  obtain ⟨H,hH,hp,hdiv⟩ := capture hr hf hd
  have hn := base_ne (E:=E) hp.ne_zero
  have hd' : 0 < H.totalDegree := by
    by_contra! he
    have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    rw [h,map_C] at hn hdiv
    have hv := (map_ne_zero_iff _ (C_injective ..)).mp hn
    exact hr.not_isUnit (isUnit_of_dvd_unit hdiv ((isUnit_iff_ne_zero.mpr hv).map C))
  have he := hr.associated_of_dvd (local_prime hp hd') hdiv
  obtain ⟨u,hu⟩ := hdiv
  have h₀ := (dvd_dvd_iff_associated.mpr he).2
  have h₁ : u.totalDegree = 0 := by
    obtain ⟨t,h⟩ := h₀
    have hc := congrArg MvPolynomial.totalDegree h
    rw [totalDegree_mul_of_isDomain hn (by intro hz;rw [hz,mul_zero] at h;exact hr.ne_zero h)] at hc
    have hu' := congrArg MvPolynomial.totalDegree hu
    rw [totalDegree_mul_of_isDomain hr.ne_zero (by intro hz;rw [hz,mul_zero] at hu;exact hn hu)] at hu'
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h₁,mul_comm] at hu
  refine ⟨u.coeff 0,fun hz => hn (by rw [hu,hz,map_zero,zero_mul]),?_⟩
  rw [←hu]
  refine factor_short ((flip_le hf hH).trans hF) (le_trans ?_ ht)
  obtain ⟨t,rfl⟩ := hH
  rw [totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hf)]
  omega
end Dew71
end
end

/- AtlasDewRows71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Module
theorem row_bound (hr : R ≠ 0) (ht : R.totalDegree ≤ 204) :
    affineHilbertFunction (Ideal.span {R}) 500 ≤ 16673702 := by
  have he := affineHilbertFunction_span_singleton hr (ht.trans (by decide : 204 ≤ 500))
  have hk : Nat.choose 299 3 ≤ Nat.choose (500-R.totalDegree+3) 3 :=
    Nat.choose_le_choose 3 (by omega)
  rw [Nat.card_fin,show 500+3=503 by decide,show Nat.choose 503 3 = 21084251 by
    rw [Nat.choose_eq_descFactorial_div_factorial];decide] at he
  rw [show Nat.choose 299 3 = 4410549 by rw [Nat.choose_eq_descFactorial_div_factorial];decide] at hk
  have hu : (4410549:ℚ) ≤ Nat.choose (500-R.totalDegree+3) 3 := by exact_mod_cast hk
  apply Nat.cast_le (α:=ℚ) |>.mp
  norm_num only [Nat.cast_ofNat] at he ⊢
  linarith only [he,hu]
theorem select_rows (hr : R ≠ 0) (ht : R.totalDegree ≤ 204)
    (he : ∀ z ∈ T,eval (j z) R = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ↥T), Fintype.card ι ≤ 16673702 ∧
      ∀ Q : MvPolynomial Coord E, Q.totalDegree ≤ 500 →
      (∀ i, eval (j (z i)) Q = 0) → ∀ y ∈ T,eval (j y) Q = 0 := by
  let I := Ideal.span {R}
  let D := quotientDegreeLE I 500
  have h₀ (z : T) : ∀ p ∈ I, aeval (j z.val) p = 0 := by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [aeval_eq_eval,map_mul,he _ z.property,zero_mul]
  let e (z : T) : D →ₗ[E] E :=
    (Ideal.Quotient.liftₐ I (aeval (j z.val)) (h₀ z)).toLinearMap.domRestrict D
  obtain ⟨ι,z,hz,hs,hi⟩ := exists_linearIndependent' E e
  let := Fintype.ofInjective z hz
  refine ⟨ι,inferInstance,z,?_,?_⟩
  · have h := hi.fintype_card_le_finrank
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at h
    exact h.trans (row_bound hr ht)
  intro Q hQ hz' y hy
  let x : D := ⟨Ideal.Quotient.mk I Q,mk_mem_quotientDegreeLE hQ⟩
  have he' (w : T) : e w x = eval (j w.val) Q := by rw [←aeval_eq_eval];rfl
  rw [←show e ⟨y,hy⟩ x = eval (j y) Q from he' _]
  have ha : e ⟨y,hy⟩ ∈ Submodule.span E (Set.range (e ∘ z)) := by
    rw [hs];exact Submodule.subset_span (Set.mem_range_self _)
  refine Submodule.span_induction (p:=fun u _ => u x = 0) ?_ rfl ?_ ?_ ha
  · rintro _ ⟨i,rfl⟩
    exact (he' _).trans (hz' i)
  · intro u v _ _ hu hv
    rw [LinearMap.add_apply,hu,hv,add_zero]
  intro a u _ hu
  rw [LinearMap.smul_apply,hu,smul_zero]
end Dew71
end
end

/- AtlasDewColumns71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Module
namespace Columns
abbrev Shape := (Fin 3 →₀ ℕ)
abbrev Form (k : Type) [Field k] := MvPolynomial (Fin 3) (Polynomial k)
variable {x : Shape}
variable {S : Finset Shape} {g : Shape → ℕ}
abbrev Tape (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  (x : S) → Polynomial.degreeLT k (g x.val)
def pack (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Tape k S g →ₗ[k] Form k where
  toFun v := ∑ x : S,monomial x.val (v x).val
  map_add' v w := by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem pack_coeff (v : Tape k S g) (x : S) :
    (pack k S g v).coeff x.val = (v x).val := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp
theorem pack_out (v : Tape k S g) (hx : x ∉ S) :
    (pack k S g v).coeff x = 0 := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
  refine sum_eq_zero fun y _ => ?_
  split
  · next he => exact False.elim (hx (he ▸ y.property))
  rfl
theorem pack_inj (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Function.Injective (pack k S g) := by
  intro x y he
  ext i : 1
  exact Subtype.ext (by rw [←pack_coeff,he,pack_coeff])
instance tape_finite : Module.Finite k (Tape k S g) := by
  have (x : S) : Module.Finite k (Polynomial.degreeLT k (g x.val)) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
      (Polynomial.degreeLTEquiv k (g x.val)).injective
  unfold Tape
  infer_instance
theorem tape_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (Tape k S g) = ∑ x ∈ S,g x := by
  unfold Tape
  rw [Module.finrank_pi_fintype]
  simp only [(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach _ _
def monomials (n : ℕ) := Finsupp.degreeLEFinset (Fin 3) n
abbrev Table (k : Type) [Field k] (n r : ℕ) := Tape k (monomials n) (fun _ => r+1)
def expand (k : Type) [Field k] (n r : ℕ) := pack k (monomials n) (fun _ => r+1)
theorem space_dim (k : Type) [Field k] (n r : ℕ) :
    finrank k (Table k n r) = (n+3).choose 3 * (r+1) := by
  have h := tape_dim k (monomials n) (fun _ => r+1)
  rw [monomials] at h
  simp only [sum_const,smul_eq_mul,Finsupp.card_degreeLEFinset,Fintype.card_fin] at h
  exact h
theorem expand_spec (u : Table k n m) :
    (expand k n m u).totalDegree ≤ n ∧ (Raw.flip (expand k n m u)).natDegree ≤ m := by
  constructor
  · apply Finset.sup_le
    intro t ht
    have hx : t ∈ monomials n := by
      by_contra hn
      exact (mem_support_iff.mp ht) (pack_out u hn)
    exact Finsupp.mem_degreeLEFinset.mp hx
  apply Raw.flip_bound.mpr
  intro t
  by_cases he : t ∈ monomials n
  · have hp : (expand k n m u).coeff t = (u ⟨t,he⟩).val := pack_coeff u ⟨t,he⟩
    rw [hp]
    have hh := (u ⟨t,he⟩).property
    rw [Polynomial.mem_degreeLT] at hh
    by_cases hz : (u ⟨t,he⟩).val = 0
    · rw [hz,Polynomial.natDegree_zero];omega
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hh)
  rw [expand,pack_out u he,Polynomial.natDegree_zero]
  omega
theorem pulse_deg (P : Polynomial k) (i : Coord) : (pulse P i).natDegree ≤ P.natDegree := by
  unfold pulse
  induction i.val with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem row_deg {P : Polynomial k} (hp : P.natDegree ≤ 136504) (u : Table k n m) :
    (eval (pulse P) (expand k n m u)).natDegree ≤ m+136504*n := by
  obtain ⟨ht,h⟩ := expand_spec u
  conv => lhs;rw [(expand k n m u).as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  have h₁ : x.degree ≤ n := (le_totalDegree hx).trans ht
  have h₂ := Raw.flip_bound.mp h x
  refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (show
    ((expand k n m u).coeff x).natDegree + 136504*x.degree ≤ m+136504*n by omega))
  refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
  rw [Finsupp.degree_eq_sum,mul_sum]
  have hh (i : Coord) := Polynomial.natDegree_pow_le_of_le (x i) ((pulse_deg P i).trans hp)
  refine (sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
    (sum_le_sum fun i _ => ?_)
  simpa only [mul_comm] using hh i
end Columns
end Dew71
end
end

/- AtlasDewNull71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
namespace Columns
variable {U : Type} [Fintype U]
abbrev colValues (k : Type) [Field k] (n m : ℕ) := Polynomial.degreeLT k (m+136504*n+1)
instance valueFinite (k : Type) [Field k] (n m : ℕ) :
    Module.Finite k (colValues k n m) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k _).toLinearMap
    (Polynomial.degreeLTEquiv k _).injective
theorem value_dim (k : Type) [Field k] (U : Type) [Fintype U] (n m : ℕ) :
    finrank k (U → colValues k n m) = Fintype.card U * (m+136504*n+1) := by
  rw [Module.finrank_pi_fintype]
  simp only [colValues,(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,
    Fintype.card_fin,sum_const,smul_eq_mul,card_univ]
def read (P : Polynomial k) (hp : P.natDegree ≤ 136504) (n m : ℕ) :
    Table k n m →ₗ[k] colValues k n m :=
  let L := ((aeval (pulse P)).toLinearMap.restrictScalars k).comp (expand k n m)
  L.codRestrict (colValues k n m) (by
    intro u
    change aeval (pulse P) (expand k n m u) ∈ Polynomial.degreeLT k _
    rw [aeval_eq_eval,Polynomial.mem_degreeLT]
    by_cases h : eval (pulse P) (expand k n m u) = 0
    · rw [h,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le (row_deg hp u)))
theorem pick (x : U → Polynomial k) (hx : ∀ i,(x i).natDegree ≤ 136504)
    (h : Fintype.card U * (m+136504*n+1) < (n+3).choose 3 * (m+1)) :
    ∃ G : MvPolynomial Coord (Polynomial k), G ≠ 0 ∧ G.totalDegree ≤ n ∧
      (Raw.flip G).natDegree ≤ m ∧ ∀ i,eval (pulse (x i)) G = 0 := by
  let L := LinearMap.pi (fun i => read (x i) (hx i) n m)
  have h' : finrank k (U → colValues k n m) < finrank k (Table k n m) := by
    rw [value_dim,space_dim];exact h
  obtain ⟨u,hu,hn⟩ := (show ∃ u,u ∈ LinearMap.ker L ∧ u ≠ 0 from by
    by_contra! he
    exact LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h'
      (eq_bot_iff.mpr (fun u hu => (Submodule.mem_bot _).mpr (he u hu))))
  have hi : expand k n m u ≠ 0 := fun e => hn
    (pack_inj _ _ _ (e.trans (map_zero (expand k n m)).symm))
  refine ⟨_,hi,(expand_spec u).1,(expand_spec u).2,?_⟩
  intro i
  rw [←aeval_eq_eval]
  exact congrArg (fun y : colValues k n m => y.val)
    (congrFun (LinearMap.mem_ker.mp hu) i)
end Columns
end Dew71
end
end

/- AtlasDewFork71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
theorem aux_numeric (U : Type) [Fintype U] (hu : Fintype.card U ≤ 16673702) :
    Fintype.card U * (600000000+136504*500+1) < (500+3).choose 3 * (600000000+1) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
theorem auxiliary (hr : R ≠ 0) (ht : R.totalDegree ≤ 204)
    (hs : T ⊆ f.labels) (he : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0) :
    ∃ G : MvPolynomial Coord (Polynomial k), G ≠ 0 ∧ G.totalDegree ≤ 500 ∧
      (Raw.flip G).natDegree ≤ 600000000 ∧
      ∀ z ∈ T,eval (fieldJet E ρ f z) (toE G) = 0 := by
  obtain ⟨U,hU,z,hz,hh⟩ := select_rows hr ht he
  let y (i : U) := (f.g (z i)).map ρ
  have hy (i : U) : (y i).natDegree ≤ 136504 := by
    exact (Polynomial.natDegree_map_le ..).trans (f.tight (hs (z i).property))
  obtain ⟨G,hG,hg,hc,hj⟩ := Columns.pick (n:=500) (m:=600000000) y hy (aux_numeric U hz)
  refine ⟨_,hG,hg,hc,hh _ ?_ ?_⟩
  · rw [Raw.base_degree];exact hg
  intro i
  change eval (ν ∘ pulse (y i)) (toE G) = 0
  rw [← map_eval,hj i,map_zero]
def ProperThrough (R : MvPolynomial Coord E) (j : K → Coord → E) (T : Finset K) :=
  ∃ Q, ¬ R ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ T,eval (j z) Q = 0
theorem height_fork (hr : Prime R) (ht : R.totalDegree ≤ 204)
    (hs : T ⊆ f.labels) (he : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0) :
    ProperThrough R (fieldJet E ρ f) T ∨ ∃ a : E, a ≠ 0 ∧ ShortEq k (C a*R) := by
  obtain ⟨G,hG,hg,hc,hj⟩ := auxiliary hr.ne_zero ht hs he
  by_cases hd : R ∣ toE G
  · exact .inr (prime_scale hr hG hd hc hg)
  exact .inl ⟨toE G,hd,by rw [Raw.base_degree];exact hg,hj⟩
end Dew71
end
end

/- AtlasDewField71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
open Iris71 Iris71.Dual
theorem field_bound {f : _root_.Dew71.Family} (w : Window f a) (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204)
    (hl : v ≤ 2*R.totalDegree) (hi : Iris71.Link.jet θ R.totalDegree v ≤ c)
    (hs : T ⊆ f.labels) (hz : ∀ z ∈ T,eval (fieldJet E κ₀ f z) R = 0)
    (he : ∀ z ∈ T,eval (fieldJet E κ₀ f z) (pderiv 2 R) ≠ 0) :
    ProperThrough R (fieldJet E κ₀ f) T ∨
      (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(4*c^3/V^2) := by
  rcases height_fork hp hm hs hz with h|⟨t,ht',h'⟩
  · exact .inl h
  right
  obtain ⟨δ,hδ⟩ := natural_exists k E
  have hn : Prime (C t * R) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr ht').map C)).prime hp
  have hd : (C t * R).totalDegree = R.totalDegree := by
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn.ne_zero) hp.ne_zero,totalDegree_C,zero_add]
  have hu : WeightCap Fin.val v (C t * R) := by
    intro x hx
    rw [mem_support_iff,coeff_C_mul] at hx
    exact hw x (mem_support_iff.mpr (right_ne_zero_of_mul hx))
  have q := regular_make κ₀ hδ f hs h' (fun z h => by rw [map_mul,hz z h,mul_zero])
    (fun z h => by rw [pderiv_C_mul,map_mul,eval_C];exact mul_ne_zero ht' (he z h))
  exact q.bill w hn hv hc hu (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
end Dew71
end
end

/- AtlasDewRescale71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem descend_prime {A B : Type} [CommRing A] [CommRing B] (π : A →+* B)
    {r : A} (hp : Prime (π r)) (h : ∀ q : A, π r ∣ π q → r ∣ q) : Prime r := by
  refine ⟨fun he => hp.ne_zero (by rw [he,map_zero]),fun hu => hp.not_isUnit (hu.map π),?_⟩
  intro x y hm
  have hg := map_dvd π hm
  rw [map_mul] at hg
  exact (hp.dvd_or_dvd hg).imp (h x) (h y)
section Dilation
variable {t u : E}
def stepSize (t : E) (i : Fin 3) := if i = 2 then t else 1
def adjust (t : E) : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E := aeval (fun i : Coord => C (stepSize t i) * (MvPolynomial.X i : MvPolynomial Coord E))
theorem adjust_var (t : E) (i : Coord) :
    adjust t (MvPolynomial.X i) = C (stepSize t i) * MvPolynomial.X i := aeval_X _ _
theorem adjust_scalar (t a : E) :
    adjust t (C a) = C a := (adjust t).commutes a
theorem adjust_inverse (h : t*u = 1) (R : MvPolynomial Coord E) :
    adjust u (adjust t R) = R := by
  have he : (adjust u).comp (adjust t) = AlgHom.id E (MvPolynomial Coord E) := by
    ext i
    rw [AlgHom.comp_apply,adjust_var,map_mul,adjust_scalar,adjust_var,←mul_assoc,←map_mul]
    have hh : stepSize t i * stepSize u i = 1 := by unfold stepSize;split <;> simp [h]
    rw [hh,map_one,one_mul];rfl
  exact DFunLike.congr_fun he R
theorem adjust_support (t : E) (R : MvPolynomial Coord E) :
    (adjust t R).support ⊆ R.support := by
  intro m hm
  by_contra hn
  have hu := mem_support_iff.mp hm
  apply hu
  rw [as_sum R,map_sum,coeff_sum]
  refine sum_eq_zero fun n hn' => ?_
  have he : n ≠ m := fun e => hn (e ▸ hn')
  rw [adjust,aeval_monomial]
  change (C _ * _ : MvPolynomial Coord E).coeff m = 0
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,←map_pow,←map_prod,←mul_assoc,←map_mul]
  have hb : (∏ i ∈ n.support,(MvPolynomial.X i : MvPolynomial Coord E)^n i) = monomial n 1 := by
    rw [monomial_eq,map_one,one_mul];rfl
  rw [hb,C_mul_monomial]
  simp [coeff_monomial,he]
end Dilation
variable {t u : E}
theorem adjust_prime (h : t*u = 1) (hp : Prime R) : Prime (adjust t R) := by
  apply descend_prime (adjust u).toRingHom
  · change Prime (adjust u (adjust t R))
    rw [adjust_inverse h];exact hp
  intro q hq
  have hh := map_dvd (adjust t) hq
  change adjust t (adjust u _) ∣ adjust t (adjust u q) at hh
  rwa [adjust_inverse ((mul_comm _ _).trans h),adjust_inverse ((mul_comm _ _).trans h)] at hh
theorem adjust_total (h : t*u = 1) (R : MvPolynomial Coord E) :
    (adjust t R).totalDegree = R.totalDegree := by
  have he : (adjust t R).support = R.support := by
    refine Subset.antisymm (adjust_support t R) ?_
    exact (show (adjust u (adjust t R)).support = R.support by rw [adjust_inverse h]) ▸
      adjust_support u (adjust t R)
  rw [totalDegree,totalDegree,he]
theorem adjust_eval (t : E) (x : Coord → E) (R : MvPolynomial Coord E) :
    eval x (adjust t R) = eval (fun i => stepSize t i * x i) R := by
  rw [←aeval_eq_eval,←aeval_eq_eval]
  have he : (aeval x).comp (adjust t) = aeval (fun i => stepSize t i * x i) := by
    ext i
    rw [AlgHom.comp_apply,adjust_var,map_mul,aeval_C,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun he R
theorem adjust_deriv (t : E) (R : MvPolynomial Coord E) :
    pderiv 2 (adjust t R) = C t * adjust t (pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [adjust_scalar,pderiv_C,map_zero,mul_zero]
  | add p q h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add,mul_add]
  | mul_X p i h =>
    rw [map_mul,pderiv_mul,h,adjust_var,pderiv_C_mul,pderiv_mul,map_add,map_mul,map_mul,adjust_var]
    by_cases he : i = 2
    · subst i
      rw [pderiv_X_self,map_one,show stepSize t 2 = t by simp [stepSize]];ring
    rw [pderiv_X_of_ne he,map_zero]
    ring
end Dew71
end
end

/- AtlasDewBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open _root_.Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra E F]
local notation "φ₀" => algebraMap E F
local notation "expand₀" => MvPolynomial.map (σ:=Coord) (algebraMap E F)
variable {D₀ : MvPolynomial (Fin 3) F}
def project (l : F →ₗ[E] E) (P : MvPolynomial Coord F) : MvPolynomial Coord E :=
  ∑ m ∈ P.support, monomial m (l (P.coeff m))
theorem project_coeff (l : F →ₗ[E] E) (P : MvPolynomial Coord F) (m : Coord →₀ ℕ) :
    (project l P).coeff m = l (P.coeff m) := by
  rw [project,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem project_mul (l : F →ₗ[E] E) (D₀ : MvPolynomial Coord F) (R : MvPolynomial Coord E) :
    project l (D₀*expand₀ R) = project l D₀ * R := by
  ext m
  rw [project_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [coeff_map,project_coeff,mul_comm,mul_comm _ (R.coeff z.2),←Algebra.smul_def,map_smul,
    smul_eq_mul]
theorem project_unit (l : F →ₗ[E] E) (hl : l 1 = 1) (R : MvPolynomial Coord E) :
    project l (expand₀ R) = R := by
  ext m
  rw [project_coeff,coeff_map]
  have hh := l.map_smul (R.coeff m) (1:F)
  rwa [Algebra.smul_def,mul_one,hl,smul_eq_mul,mul_one] at hh
theorem descend_dvd (h : expand₀ R ∣ expand₀ Q) : R ∣ Q := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero E (one_ne_zero : (1:F) ≠ 0)
  let b := (l 1)⁻¹ • l
  have hb : b 1 = 1 := by rw [show b 1 = (l 1)⁻¹ * l 1 from rfl,inv_mul_cancel₀ hl]
  obtain ⟨P,hP⟩ := h
  refine ⟨project b P,?_⟩
  rw [←project_unit b hb Q,hP,mul_comm,project_mul,mul_comm]
theorem base_prime (h : Prime (expand₀ R)) : Prime R :=
  descend_prime _ h (fun _ => descend_dvd)
theorem base_support (R : MvPolynomial Coord E) : (expand₀ R).support = R.support :=
  support_map_of_injective _ (algebraMap E F).injective
theorem base_total (R : MvPolynomial Coord E) : (expand₀ R).totalDegree = R.totalDegree := by
  rw [totalDegree,totalDegree,base_support]
end Dew71
end
end
end Twice
