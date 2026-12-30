import ProximityPrize.SubmissionLower.Frost088
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Tarn7101
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.RevisedSky083
import ProximityPrize.SubmissionLower.RevisedSecondOrder
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.RevisedCeiling
import ProximityPrize.SubmissionLower.PriceAtlas7112

set_option linter.all false
set_option Elab.async false

section UnitFrost092
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
theorem curve_forced {τ : Type} [Finite τ] {L : Embedding E (Fin 3) τ}
    (hp : P.IsPrime) (hd : dim P = 1) (hi : Set.InjOn j (T : Set K))
    (h : ¬ Cap (load P T j (fun _ => 1)) 1 (a * coeff L P 1))
    (he : L.lifts G s) (hl : s < a*l) (hv : ∀ z ∈ T, G ∈ thick (j z) l) :
    G ∈ P := by
  by_contra hn
  have heq : volume (L.pull P) (T.image (L.image ∘ j)) = load P T j (fun _ => 1) := by
    rw [load_one hi,←Finset.image_image,L.volume_eq]
    congr 2
    exact Subsingleton.elim _ _
  obtain ⟨n,hn'⟩ := Aster71.not_linear_bound h l
  have hdim := (L.dimension P).trans hd
  have hinj : Set.InjOn (L.image ∘ j) (T : Set K) :=
    fun _ hz _ hy he => hi hz hy (L.image_inj he)
  have hh : Aster71.CurveLevel (L.pull P) T (L.image ∘ j) 1 a l n := by
    refine ⟨hp.comap L.tile,hdim,hinj,by decide,?_⟩
    rw [heq,Aster71.curveRate,Polynomial.leadingCoeff,show
      (affineHilbertPolynomial (L.pull P)).natDegree = 1 from hdim]
    simpa [coeff] using hn'
  obtain ⟨U,hU,hU'⟩ := he
  have hx : U ∉ L.pull P := by
    rw [Embedding.pull,Ideal.mem_comap,hU'];exact hn
  have hu (z : K) (hz : z ∈ T) : U ∈ L.pull P ⊔ thick ((L.image ∘ j) z) (l*1) := by
    rw [mul_one,Function.comp_apply,L.pull_local,Embedding.pull,Ideal.mem_comap,hU']
    exact Ideal.mem_sup_right (hv z hz)
  have hc := hh.normalized (ord:=fun _ => l) hx hu (fun _ _ => le_rfl) hU
  rw [←Finset.sum_mul,hh.total,one_mul] at hc
  exact (not_le_of_gt hl) (by exact_mod_cast hc)
theorem Tariff.lifts (h : Tariff B B.a B.b G s) : (B.chart E).lifts G s :=
  B.lift (by rw [mul_comm];exact h.first) (by rw [mul_comm];exact h.second)
end Dew71
end
end

/- AtlasDewExpand71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem stable_constants (f : L →ₐ[E] E) [Module.Finite E A] [Module.Finite E B]
    (ha : 1 ∈ A) (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A) :
    finrank E B ≤ 1 := by
  have hg : Function.Injective (f.toLinearMap.domRestrict B) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,hx⟩ hx₀
    change f x = 0 at hx₀
    apply Subtype.ext
    change x = 0
    by_contra hn
    let g := LinearMap.mulLeft E x
    have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hn he
    have hl : A.map g ≤ A := by
      rintro _ ⟨z,hz,rfl⟩
      change x*z ∈ A
      rw [mul_comm];exact h z hz x hx
    have he := Submodule.eq_of_le_of_finrank_le hl
      (Submodule.equivMapOfInjective g hi A).finrank_eq.le
    obtain ⟨u,_,hu⟩ := show (1:L) ∈ A.map g from he.symm ▸ ha
    change x*u = 1 at hu
    have hh := congrArg f hu
    rw [map_mul,hx₀,zero_mul,map_one] at hh
    exact zero_ne_one hh
  simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange (z : L) (hz : z ≠ 0) [Module.Finite E A] [Module.Finite E B] :
    finrank E ↥(A ⊔ B.map (LinearMap.mulLeft E z)) +
        finrank E ↥(B ⊓ A.comap (LinearMap.mulLeft E z)) = finrank E A + finrank E B := by
  let g := LinearMap.mulLeft E z
  have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hz he
  have he : (B ⊓ A.comap g).map g = A ⊓ B.map g := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hy',_,hy,rfl⟩
    rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  rw [(Submodule.equivMapOfInjective g hi (B ⊓ A.comap g)).finrank_eq,he,
    Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end Dew71
end
end

/- AtlasDewKemperman71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem point_product (f : L →ₐ[E] E) [Module.Finite E D]
    [Module.Finite E A] [Module.Finite E B] (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ D) :
    finrank E A + finrank E B ≤ finrank E D + 1 := by
  generalize hn : finrank E B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    have ht : A ≤ D := fun x hx => by simpa only [mul_one] using h x hx 1 hb
    by_cases he : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A
    · rw [←hn]
      exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
    push Not at he
    obtain ⟨z,hz,b,hb',hzb⟩ := he
    have hz' : z ≠ 0 := by rintro rfl; simp at hzb
    let g := LinearMap.mulLeft E z
    let U := A ⊔ B.map g
    let V := B ⊓ A.comap g
    have hv : V ≤ B := inf_le_left
    have hs : finrank E V < n := by
      rw [←hn]
      by_contra! hh
      have hx : b ∈ V := (Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
      exact hzb hx.2
    have hw : (1:L) ∈ U := (show A ≤ U from le_sup_left) ha
    have hw' : (1:L) ∈ V := ⟨hb,by change z*1 ∈ A;simpa using hz⟩
    have hh (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x*y ∈ D := by
      obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      change (p+z*q)*y ∈ D
      rw [add_mul,mul_right_comm z q y]
      exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
    have h₁ := ih _ hs hw hw' hh rfl
    have h₂ : finrank E U + finrank E V = finrank E A + finrank E B := rank_exchange z hz'
    omega
open MvPolynomial Koala73.Geometry Filter
variable {σ : Type} [Finite σ] {P : Ideal (MvPolynomial σ E)} {x : σ → E}
theorem curve_section (hp : P.IsPrime) (hx : x ∈ zeroLocus E P) (n m : ℕ) :
    affineHilbertFunction P n + affineHilbertFunction P m ≤ affineHilbertFunction P (n+m)+1 := by
  let f := Ideal.Quotient.liftₐ P (aeval x) (fun _ h => hx _ h)
  have hu (q : ℕ) : (1 : MvPolynomial σ E ⧸ P) ∈ quotientDegreeLE P q :=
    mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
  change finrank E (quotientDegreeLE P n) + finrank E (quotientDegreeLE P m) ≤
    finrank E (quotientDegreeLE P (n+m)) + 1
  apply point_product f (hu n) (hu m)
  intro a ha b hb
  obtain ⟨a,ha',rfl⟩ := mem_quotientDegreeLE.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_quotientDegreeLE.mp hb
  rw [←map_mul]
  exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) (n : ℕ) :
    (affineHilbertFunction P n:ℚ) ≤ n*(affineHilbertPolynomial P).leadingCoeff+1 := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
  have h : (affineHilbertFunction P n:ℚ) + affineHilbertFunction P q ≤
      affineHilbertFunction P (n+q)+1 := by exact_mod_cast curve_section hp hx n q
  have hd' : (affineHilbertPolynomial P).natDegree = 1 := hd
  have he (m : ℕ) (hm : q ≤ m) :
      (affineHilbertFunction P m:ℚ) =
        (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0 := by
    rw [←hq m hm,Polynomial.leadingCoeff,hd']
    conv_lhs => rhs; rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  rw [he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
  linarith only [h]
end Dew71
end
end

/- AtlasDewSections71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
theorem shrink_section (h : I ≤ P)
    (hc : affineHilbertFunction P n < affineHilbertFunction I n) :
    ∃ g : MvPolynomial (Fin 3) E, g ∈ P ∧ g ∉ I ∧ g.totalDegree ≤ n := by
  let f := ((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
    (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
  exact fun hm => hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3 (m : ℕ) :
    (((m+3).choose 3 : ℕ) : ℚ) = ((m:ℚ)+1)*(m+2)*(m+3)/6 := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
  norm_num [Nat.descFactorial,Nat.factorial] at h
  linarith only [h]
theorem section_low (hr : R ≠ 0) (hb : R.totalDegree ≤ n) :
    R.totalDegree*((n:ℚ)-R.totalDegree)^2/2 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  rw [affineHilbertFunction_span_singleton hr hb,Nat.card_fin,choose3,choose3,Nat.cast_sub hb]
  have hd := Nat.cast_nonneg (α:=ℚ) R.totalDegree
  have hh : 0 ≤ (n:ℚ) - R.totalDegree := sub_nonneg.mpr (by exact_mod_cast hb)
  linarith only [hd, mul_nonneg hd hh,mul_nonneg (sq_nonneg (R.totalDegree:ℚ)) hh,
    sq_nonneg (R.totalDegree:ℚ),pow_nonneg hd 3]
theorem auxiliary_section (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hr : R ≠ 0) (hm : R ∈ P)
    (hb : R.totalDegree ≤ n)
    (hn : (n:ℚ)*(affineHilbertPolynomial P).leadingCoeff+1 <
      R.totalDegree*((n:ℚ)-R.totalDegree)^2/2) :
    ∃ g : MvPolynomial (Fin 3) E, g ∈ P ∧ g ∉ Ideal.span {R} ∧ g.totalDegree ≤ n := by
  apply shrink_section ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  exact_mod_cast (curve_section_bound hp hd hx n).trans_lt (hn.trans_le (section_low hr hb))
end Dew71
end
end

/- AtlasDewWindow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
structure SliceWindow (b v : ℕ) (e : ℚ) (n l s : ℕ) : Prop where
  degree : b ≤ n
  room : (n:ℚ)*e+1 < b*((n:ℚ)-b)^2/2
  order : (n:ℚ)*b < l*e
  cost : n ≤ s*v
  budget : s+l ≤ 75184
theorem section_window {e : ℚ} (hb : 1 ≤ b) (hb' : b ≤ 204) (hv : 1 ≤ v) (hv' : v ≤ 40)
    (he : 1 ≤ e) (he' : e ≤ 33000*v*b) :
    ∃ n l s : ℕ, SliceWindow b v e n l s := by
  have hb₀ : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hb₁ : (b:ℚ) ≤ 204 := by exact_mod_cast hb'
  have hv₀ : (1:ℚ) ≤ v := by exact_mod_cast hv
  have hv₁ : (v:ℚ) ≤ 40 := by exact_mod_cast hv'
  have hb₂ := Nat.cast_nonneg (α:=ℚ) b
  by_cases h : e ≤ 10*b
  · refine ⟨300,62000,300,⟨by omega,?_,?_,by omega,by decide⟩⟩ <;> push_cast
    · have hh : 96^2 ≤ ((300:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith only [h,hb₀,mul_le_mul_of_nonneg_left hh hb₂]
    linarith only [he,hb₁]
  by_cases h' : e ≤ 500*b
  · refine ⟨6800,681,6800,⟨by omega,?_,?_,by omega,by decide⟩⟩ <;> push_cast
    · have hh : 6500^2 ≤ ((6800:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith only [h',hb₀,mul_le_mul_of_nonneg_left hh hb₂]
    linarith only [h,hb₀]
  refine ⟨68000*v,5500,68000,⟨by omega,?_,?_,le_rfl,by decide⟩⟩ <;> push_cast
  · have hh : (67700*(v:ℚ))^2 ≤ (68000*(v:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
    have hl := one_le_mul_of_one_le_of_one_le hb₀ (one_le_pow₀ hv₀ (n:=2))
    linarith only [hl,mul_le_mul_of_nonneg_left hh hb₂,
      mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℚ) v)]
  linarith only [h',hb₀,mul_le_mul_of_nonneg_right hv₁ hb₂]
theorem curve_one [Infinite E] (hp : P.IsPrime) (hd : dim P = 1) :
    1 ≤ (affineHilbertPolynomial P).leadingCoeff := by
  have h := Atlas71.Multi.ordinary_deg (K:=E) P
  have h₀ := affineDegree_pos hp.ne_top
  rw [←h,Atlas71.Multi.deg,Atlas71.Multi.mixed] at h₀
  have h₁ : (1:ℚ) ≤ affineDegree P := by
    rw [←h,Atlas71.Multi.deg,Atlas71.Multi.mixed]
    have hh : (0:ℤ) < Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)) :=
      by exact_mod_cast h₀
    exact_mod_cast (show (1:ℤ) ≤ Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)) by omega)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₁
  simpa using h₁
end Dew71
end
end

/- AtlasDewOrder71a -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
def plain (E : Type) [Field E] : Embedding E (Fin 3) (Fin 3) :=
  ⟨AlgHom.id E _,id,fun _ => rfl⟩
theorem plain_coeff (hd : dim P = m) :
    coeff (plain E) P m = (affineHilbertPolynomial P).leadingCoeff := by
  have hh : (plain E).pull P = P := by ext; rfl
  rw [coeff,hh,Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = m from hd]
theorem tangent_by_cut [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 1) (hm : R ∈ P)
    (hr : Prime R) (hs : dim (Ideal.span {R}) = 2)
    (hg : G ∉ Ideal.span {R}) (he : G.totalDegree ≤ n)
    (ho : (n:ℚ)*R.totalDegree < l*(affineHilbertPolynomial P).leadingCoeff)
    (hl : l < 2130706433)
    (ht : Still ((scalarMotion d R).differential d) P l G) :
    Tangent ((scalarMotion d R).differential d) P := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have h₁ : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have h₂ : (Ideal.span {R} ⊔ Ideal.span {G}) ≤
      Still.ideal ((scalarMotion d R).differential d) P l :=
    sup_le (fun _ hx => h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr hm) hx l)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have h₃ : dim (Ideal.span {R} ⊔ Ideal.span {G}) ≤ 1 :=
    (cut_drop hi hg).trans_eq (by rw [hs])
  apply Tangent.of_budget (B:=plain E) hp hl h₃ h₂
  have ha : (plain E).lifts G n := ⟨G,he,rfl⟩
  refine (coeff_allowed hi hs hg (lift_allowed ha)).trans_lt ?_
  have hh := affineDegree_span_singleton hr.ne_zero
  rw [affineDegree,show (affineHilbertPolynomial (Ideal.span {R})).natDegree = 2 from hs] at hh
  rw [plain_coeff hs,plain_coeff hd]
  norm_num [Nat.factorial] at hh ⊢
  rw [mul_assoc,hh]
  exact ho
end Dew71
end
end

/- AtlasDewPlan71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
structure Duty (B : Box (Fin 3)) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E)
    (v : ℕ) : Prop where
  total : B.S = fun _ => 1
  index : B.T = Fin.val
  height : B.b = 2*v
  cap : 2*v ≤ B.a
  pos : 1 ≤ v
  upper : v ≤ 40
  degree : 1 ≤ R.totalDegree
  small : R.totalDegree ≤ 204
  prime : Prime R
  dim_eq : dim (Ideal.span {R}) = 2
  ordinary : (scalarMotion d R).Small B.S B.a
  speed : (scalarMotion d R).Small B.T B.b
  area : 2*coeff (B.chart E) (Ideal.span {R}) 2 ≤ 6*R.totalDegree*(v:ℚ)^2
structure Trial (B : Box (Fin 3)) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E)
    (v : ℕ) (P : Ideal (MvPolynomial (Fin 3) E)) (T : Finset K)
    (j : K → Fin 3 → E) (a : ℕ) : Prop extends Active P T j 0 where
  duty : Duty B d R v
  mem : R ∈ P
  inj : Set.InjOn j (T : Set K)
  allowed : 75184 ≤ a
  regular : ∀ z ∈ T, (scalarMotion d R).Regular d (j z)
  excess : ¬ Cap (load P T j (fun _ => 1)) 1 (a * coeff (B.chart E) P 1)
theorem Duty.grow (q : Duty B d R v) (hd : dim P = m) :
    (affineHilbertPolynomial P).leadingCoeff * (v:ℚ)^m ≤ coeff (B.chart E) P m := by
  apply Box.grow_coeff q.pos _ _ hd
  · intro i;rw [q.total,mul_one];have := q.cap;omega
  · intro i;rw [q.index,q.height,mul_comm];exact Nat.mul_le_mul_right v (by omega)
theorem Duty.fits (q : Duty B d R v) (hg : G.totalDegree ≤ s*v) :
    Tariff B B.a B.b G s := by
  constructor
  · rw [q.total]
    apply WeightCap.of_total
    exact hg.trans (Nat.mul_le_mul_left s (by have := q.cap;omega))
  · rw [q.index,q.height]
    refine (weight_ordinary (W:=Fin.val) (k:=2) (fun i => by omega) G).mono ?_
    rw [mul_comm 2,←mul_assoc]
    exact Nat.mul_le_mul_right _ hg
theorem Duty.step (q : Duty B d R v) (h : Tariff B B.a B.b G s) :
    Tariff B B.a B.b ((scalarMotion d R).differential d G) (s+1) :=
  ⟨q.ordinary.growth h.first,q.speed.growth h.second⟩
end Dew71
end
end

/- AtlasDewConstraint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
theorem Trial.still (h : Trial B d R v P T j a) (hg : Tariff B B.a B.b G s)
    (hv : ∀ z ∈ T, G ∈ thick (j z) w) (hn : s+n ≤ a*w) :
    Still ((scalarMotion d R).differential d) P n G := by
  intro i hi
  have hu : Tariff B B.a B.b (((scalarMotion d R).differential d)^[i] G) (s+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact h.duty.step ih
  apply curve_forced h.prime h.dimension h.inj h.excess hu.lifts (by omega : s+i < a*w)
  intro z hz
  exact (Tangent.thickened (h.regular z hz).velocity w).still (hv z hz) n i hi
theorem Trial.aux [CharP E 2130706433] [Infinite E] (h : Trial B d R v P T j a)
    (he : (affineHilbertPolynomial P).leadingCoeff ≤ 33000*v*R.totalDegree) :
    Tangent ((scalarMotion d R).differential d) P := by
  have q := h.duty
  obtain ⟨n,l,s,hq⟩ := section_window q.degree q.small q.pos q.upper (curve_one h.prime h.dimension) he
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt h.two)
  obtain ⟨g,hg,hg',hd⟩ := auxiliary_section h.prime h.dimension (h.data z hz) q.prime.ne_zero
    h.mem hq.degree hq.room
  have hv (z : K) (hz : z ∈ T) : g ∈ thick (j z) 1 :=
    thick_one.mpr (h.data z hz _ hg)
  have hu := h.still (q.fits (hd.trans hq.cost)) hv
    (n:=l) (by rw [mul_one]; exact hq.budget.trans h.allowed)
  exact tangent_by_cut h.prime h.dimension h.mem q.prime q.dim_eq hg' hd hq.order
    (by have := hq.budget;omega) hu
theorem Trial.large [CharP E 2130706433] (h : Trial B d R v P T j a)
    (he : 33000*v*R.totalDegree < (affineHilbertPolynomial P).leadingCoeff)
    (hg : Tariff B B.a B.b G s) (hx : G ∉ Ideal.span {R}) (hs : s ≤ 1772662608)
    (ht : Still ((scalarMotion d R).differential d) P 330000 G) :
    Tangent ((scalarMotion d R).differential d) P := by
  have q := h.duty
  have hi := Ideal.isPrime_span_singleton_of_prime q.prime
  have h₁ : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have h₂ : (Ideal.span {R} ⊔ Ideal.span {G}) ≤
      Still.ideal ((scalarMotion d R).differential d) P 330000 :=
    sup_le (fun _ hh => h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) hh _)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have h₃ : dim (Ideal.span {R} ⊔ Ideal.span {G}) ≤ 1 :=
    (cut_drop hi hx).trans_eq (by rw [q.dim_eq])
  apply Tangent.of_budget (B:=B.chart E) h.prime (by decide : 330000 < 2130706433) h₃ h₂
  refine (coeff_allowed hi q.dim_eq hx (lift_allowed hg.lifts)).trans_lt ?_
  have h₄ := q.grow h.dimension
  have h₅ := mul_lt_mul_of_pos_right he (by exact_mod_cast q.pos : (0:ℚ) < v)
  have h₆ := mul_le_mul (by exact_mod_cast hs : (s:ℚ) ≤ 1772662608) q.area
    (mul_nonneg (by norm_num) (coeff_nonneg q.dim_eq.le)) (by norm_num)
  push_cast
  norm_num only [pow_one] at h₄
  linarith only [h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℚ) R.totalDegree) (sq_nonneg (v:ℚ))]
end Dew71
end
end

/- AtlasDewCalibrate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
def width (f : Family) : Rate := ⟨2*f.gap⟩
def precision : ℕ := 1100000
def Window (f : Family) (a : ℕ) :=
  (f.gap = 19048 ∧ a = 76142) ∨ (f.gap = 19107 ∧ a = 76446) ∨ (f.gap = 21051 ∧ a = 84060)
theorem Window.allow (q : Window f a) : 75184 ≤ a := by rcases q with h|h|h <;> omega
def ChartWindow (f : Family) (a : ℕ) :=
  (f.gap = 19048 ∧ a = 76362) ∨ (f.gap = 19107 ∧ a = 76666) ∨ (f.gap = 21051 ∧ a = 84280)
theorem ChartWindow.allow (q : ChartWindow f a) : 75184 ≤ a := by rcases q with h|h|h <;> omega
theorem width_order (b : f.Basis) : b.d < (width f).x := by
  have := b.range
  have := f.low
  simp only [width]
  omega
theorem ChartWindow.slack (q : ChartWindow f a) (b : f.Basis) :
    (width f).wt b.d + 330000 ≤ a*((width f).x-f.gap) := by
  rcases q with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> simp only [Rate.wt,width,h] <;> omega
theorem width_max (b : f.Basis) : (width f).wt b.d ≤ 1772662608 := by
  have hx : (width f).x ≤ 42102 := by have := f.high; simp only [width];omega
  have hh := Nat.mul_le_mul hx hx
  unfold Rate.wt
  omega
theorem width_valid (b : f.Basis) : (width f).Valid b.d := by
  have hx : (width f).x ≤ 42102 := by have := f.high; simp only [width];omega
  have hd := b.range.trans f.high
  exact ⟨hd,hx,by have := width_max b;omega⟩
theorem width_length (f : Family) : 2*(width f).x + 1000000 ≤ precision := by
  simp only [precision,width]
  have := f.high
  omega
def testDet (b : f.Basis) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E) (ι : K →+* E)
    (u : E) := (scalarMotion d R).check d b ι u precision (width f).x
theorem Duty.witness_tariff (q : Duty B d R v) (b : f.Basis) (ι : K →+* E) (u : E) :
    Tariff B B.a B.b (testDet b d R ι u) ((width f).wt b.d) := by
  have hn : 2*(width f).x ≤ precision := by have := width_length f;omega
  exact ⟨q.ordinary.check _ _ _ _ (width_order b).le hn,
    q.speed.check _ _ _ _ (width_order b).le hn⟩
theorem witness_order (b : f.Basis) (hj : JetData f ι u d j T 2 precision)
    (hr : ∀ z ∈ T,(scalarMotion d R).Regular d (j z)) :
    ∀ z ∈ T, testDet b d R ι u ∈ thick (j z) ((width f).x-f.gap) := by
  apply hj.check hr rfl b rfl
  · simp only [width];omega
  have := width_length f;omega
theorem Trial.invariant [CharP E 2130706433] [Infinite E]
    (h : Trial B d R v P T j a) (w : ChartWindow f a) (b : f.Basis)
    (hj : JetData f ι u d j T 2 precision) (hn : testDet b d R ι u ∉ Ideal.span {R}) :
    testDet b d R ι u ∈ P ∧ Tangent ((scalarMotion d R).differential d) P := by
  have ht := h.duty.witness_tariff b ι u
  have hs := h.still ht (witness_order b hj h.regular) (w.slack b)
  refine ⟨hs 0 (by decide),?_⟩
  rcases le_or_gt (affineHilbertPolynomial P).leadingCoeff (33000*v*R.totalDegree) with he|he
  · exact h.aux he
  exact h.large he ht hn (width_max b) hs
end Dew71
end
end

/- AtlasDewPacket71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
structure RegularPacket (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (j : K → Fin 3 → E) (ι : K →+* E) (d : Derivation ℤ E E)
    (R : MvPolynomial (Fin 3) E) (T : Finset K) : Prop where
  jets : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 precision
  regular : ∀ z ∈ T,(scalarMotion d R).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  lift : ∃ κ₀ : K →+* k, ι = (lifted E).comp κ₀
  natural : NaturalDeriv k d
  short : ShortEq k R
theorem RegularPacket.sub (p : RegularPacket k f j ι d R T) (hs : S ⊆ T) :
    RegularPacket k f j ι d R S :=
  ⟨p.jets.sub hs le_rfl,fun z hz => p.regular z (hs hz),fun z hz => p.sites z (hs hz),
    p.lift,p.natural,p.short⟩
theorem RegularPacket.rank (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (h : Active P T j m) (hm : R ∈ P)
    (ht : Tangent ((scalarMotion d R).differential d) P) (b : f.Basis)
    (hs : testDet b d R ι (ν Polynomial.X) ∈ P)
    (hc : ChartBound k P (testDet b d R ι (ν Polynomial.X)) m) :
    Cap (load P T j (fun _ => 1)) (m+1)
      (closedScale m v * (affineHilbertPolynomial P).leadingCoeff) := by
  obtain ⟨κ₀,hι⟩ := p.lift
  have hh : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0 := by
    intro i hi
    rw [←Nat.cast_add_one]
    exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) hi ((CharP.cast_eq_zero_iff _ _ _).mp he)
  have hw := q.speed
  rw [q.index,q.height] at hw
  exact h.closed p.jets p.regular ht hs (width_order b) hι p.natural hh (width_valid b) (show (width f).x ≤ 2*f.gap from le_rfl)
    (width_length f) (by decide) q.pos hw hm p.short hc
theorem RegularPacket.transverse (p : RegularPacket k f j ι d R T)
    (w : ChartWindow f a) (b : f.Basis)
    (hn : testDet b d R ι (ν Polynomial.X) ∉ Ideal.span {R}) (h : Trial B d R v P T j a) : False := by
  obtain ⟨hm,ht⟩ := h.invariant w b p.jets hn
  have hc := p.rank h.duty h.toActive h.mem ht b hm
    (chart_two h.mem p.short h.duty.prime hn hm (.inr rfl))
  apply h.excess
  refine cap_mono hc (fun _ => le_rfl) ?_
  have hg := h.duty.grow h.dimension
  have hv : 1 ≤ (v:ℚ) := by exact_mod_cast h.duty.pos
  have hp := curve_one h.prime h.dimension
  have ha : (75184:ℚ) ≤ a := by exact_mod_cast h.allowed
  have h₁ := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hp)
  change (45:ℚ) * _ ≤ _
  rw [show (0:ℕ)+1 = 1 from rfl,pow_one] at hg
  linarith only [h₁,hp,hg,mul_le_mul_of_nonneg_right ha
    (coeff_nonneg (B:=B.chart E) (show dim P ≤ 1 from h.dimension.le))]
end Dew71
end
end

/- AtlasDewSurfaceRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
theorem RegularPacket.curve_cap (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : ChartWindow f a) (b : f.Basis)
    (hn : testDet b d R ι (ν Polynomial.X) ∉ Ideal.span {R}) :
    RateCap (B.chart E) (Ideal.span {R}) T j (fun _ => 1) 1 ((a:ℚ)/(1:ℕ)) := by
  intro P hP hp hd
  rw [←load_incident P T j _, Nat.cast_one,div_one]
  have ha := w.allow
  by_cases h₂ : (incident P T j).card ≤ 1
  · exact load_unit hd (by exact_mod_cast (show (incident P T j).card ≤ a by omega))
  by_contra ht
  have p' := p.sub (incident_sub (P:=P) (u:=j))
  exact p'.transverse w b hn ⟨⟨hp,hd,by decide,fun _ hz => (mem_incident.mp hz).2,
    by omega⟩,q,hP (Ideal.mem_span_singleton_self _),p'.jets.inj,ha,p'.regular,ht⟩
theorem RegularPacket.surface_cap (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : ChartWindow f a) (b : f.Basis) :
    Cap (load (Ideal.span {R}) T j (fun _ => 1)) 2
      ((a:ℚ)*(a+1)*coeff (B.chart E) (Ideal.span {R}) 2) := by
  have ha := w.allow
  have ha' : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have ha₂ : (120000000:ℚ) ≤ (a:ℚ)*(a+1) := by nlinarith
  have hp := Ideal.isPrime_span_singleton_of_prime q.prime
  by_cases hn : testDet b d R ι (ν Polynomial.X) ∈ Ideal.span {R}
  · by_cases hc : T.card ≤ 1
    · exact load_unit q.dim_eq (le_trans (show (T.card:ℚ) ≤ 1 by exact_mod_cast hc) (by linarith only [ha₂]))
    have h : Active (Ideal.span {R}) T j 1 := ⟨hp,q.dim_eq,by decide,p.sites,by omega⟩
    have hm := Ideal.mem_span_singleton_self R
    have hr := p.rank q h hm (Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _))
      b hn (chart_three hm p.short q.prime.ne_zero)
    refine cap_mono hr (fun _ => le_rfl) ?_
    have hg := q.grow q.dim_eq
    have hv : 1 ≤ (v:ℚ) := by exact_mod_cast q.pos
    have hp' : 0 ≤ (affineHilbertPolynomial (Ideal.span {R})).leadingCoeff :=
      (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top).le
    have h₀ := mul_le_mul_of_nonneg_left (show (v:ℚ) ≤ (v:ℚ)^2 by nlinarith) hp'
    change (120000000:ℚ)*(v:ℚ)*_ ≤ _
    linarith only [h₀,hg,mul_le_mul_of_nonneg_right ha₂
      (coeff_nonneg (B:=B.chart E) q.dim_eq.le)]
  · simpa only [Nat.cast_one,div_one] using (p.curve_cap q w b hn).surface
      (by omega) (by decide) _ le_rfl hp q.dim_eq
theorem RegularPacket.count (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : ChartWindow f a) (b : f.Basis) :
    (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(2*coeff (B.chart E) (Ideal.span {R}) 2) := by
  have hc := Aster71.cap_points (d:=2) (by simp) p.sites (p.surface_cap q w b)
  norm_num [Nat.factorial] at hc
  linarith only [hc]
end Dew71
end
end

/- AtlasDewTile71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem ordinary_sum (x : Fin 3 →₀ ℕ) :
    Finsupp.weight (fun _ => (1:ℕ)) x = jetF threeSlots x := by
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three]
  change x 0 • (1:ℕ) + x 1 • (1:ℕ) + x 2 • (1:ℕ) = x 0 + x 1 + x 2
  simp
theorem index_sum (x : Fin 3 →₀ ℕ) :
    Finsupp.weight Fin.val x = idxF threeSlots x := by
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three]
  change x 0 • (0:ℕ) + x 1 • (1:ℕ) + x 2 • (2:ℕ) = x 1 + 2*x 2
  simp [mul_comm]
def wedge (E : Type) [Field E] (s v : ℕ) := boxSpace threeSlots E (2*s) (2*v) zeroS
theorem inside_iff (hs : v ≤ s) (n : ℕ) (x : Fin 3 →₀ ℕ) :
    inside (fun _ => 1) Fin.val (2*s) (2*v) n x ↔ x ∈ n • box threeSlots (2*s) (2*v) zeroS := by
  rw [inside,ordinary_sum,index_sum,box_powers threeSlots (by omega : 2*v ≤ 2*s),
    mul_comm (2*s),mul_comm (2*v),mul_left_comm n 2 v]
  exact ⟨fun h => ⟨h.1,h.2,fun i => Fin.elim0 i⟩,fun h => ⟨h.1,h.2.1⟩⟩
def double (hv : 1 ≤ v) (hs : v ≤ s) : Box (Fin 3) where
  S := fun _ => 1
  T := Fin.val
  a := 2*s
  b := 2*v
  positive := fun _ => le_rfl
  first := fun _ => by omega
  second := fun i => by omega
  split := by
    intro n x h
    rw [inside_iff hs,succ_nsmul,Set.mem_add] at h
    obtain ⟨u,hu,t,ht,rfl⟩ := h
    exact ⟨u,t,rfl,(inside_iff hs _ _).mpr hu,(inside_iff hs _ _).mpr (by rwa [one_nsmul])⟩
theorem wedge_var (hv : 1 ≤ v) (hs : v ≤ s) (i : (double hv hs).Exps 1) :
    ((double hv hs).chart E).tile (MvPolynomial.X i) ∈ wedge E s v := by
  rw [Box.tile_var,wedge,boxSpace,mem_restrictSupport_iff]
  have h := (inside_iff hs 1 i.val).mp i.property
  rw [one_nsmul] at h
  intro y hy
  rwa [Finset.mem_singleton.mp (support_monomial_subset hy)]
theorem tile_map {σ τ : Type} (M : Submodule E (MvPolynomial σ E))
    (π : MvPolynomial τ E →ₐ[E] MvPolynomial σ E)
    (hu : (1:MvPolynomial σ E) ∈ M) (hx : ∀ i, π (MvPolynomial.X i) ∈ M)
    {p : MvPolynomial τ E} (hp : p.totalDegree ≤ n) : π p ∈ M^n := by
  have h (d : τ →₀ ℕ) (a : E) (hd : d.degree ≤ n) :
      π (monomial d a) ∈ M^n := by
    have hc : π (C a) ∈ M^0 := by
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨a,(π.commutes a).symm⟩
    clear hp
    induction n generalizing d with
    | zero =>
      rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd),monomial_zero']
      exact hc
    | succ n ih =>
      by_cases he : d = 0
      · rw [he,monomial_zero']
        exact power_inc hu (Nat.zero_le _) hc
      obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr he
      have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
      rw [map_add,Finsupp.degree_single] at hg
      have hm := Submodule.mul_mem_mul (ih (d-Finsupp.single i 1) (by omega)) (hx i)
      rw [pow_succ]
      rw [←map_mul,MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] at hm
      exact hm
  conv_rhs => rw [as_sum p,map_sum]
  exact Submodule.sum_mem _ fun u hu => h u _ (Finset.sup_le_iff.mp hp u hu)
theorem wedge_lift (hv : 1 ≤ v) (hs : v ≤ s) (h : R ∈ (wedge E s v)^n) :
    ((double hv hs).chart E).lifts R n := by
  have hi := box_pow threeSlots h
  rw [boxSpace,mem_restrictSupport_iff] at hi
  apply Box.lift
  · intro x hx
    change Finsupp.weight (fun _ => (1:ℕ)) x ≤ (2*s)*n
    rw [ordinary_sum,mul_comm]
    exact (hi hx).1
  intro x hx
  change Finsupp.weight Fin.val x ≤ (2*v)*n
  rw [index_sum,mul_comm]
  exact (hi hx).2.1
end Dew71
end
end

/- AtlasDewWedge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem wedge_rank (hv : 1 ≤ v) (hs : v ≤ s) (P : Ideal (MvPolynomial Coord E)) (n : ℕ) :
    (affineHilbertFunction (((double hv hs).chart E).pull P) n:ℤ) =
    col P ((wedge E s v)^n) := by
  let G := (double hv hs).chart E
  let L := (G.factor P).toLinearMap.domRestrict (quotientDegreeLE (G.pull P) n)
  have hi : Function.Injective L :=
    fun _ _ h => Subtype.ext ((G.factor_bij P).1 h)
  have he : LinearMap.range L = ((wedge E s v)^n).map (Ideal.Quotient.mkₐ E P).toLinearMap := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hx
      exact ⟨G.tile p,tile_map _ _ (box_one threeSlots) (wedge_var hv hs) hp,rfl⟩
    rintro ⟨p,hp,rfl⟩
    obtain ⟨Q,hQ,he⟩ := wedge_lift hv hs hp
    refine ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,?_⟩
    change Ideal.Quotient.mk P (((double hv hs).chart E).tile Q) = _
    rw [he]
    rfl
  rw [Atlas71.Multi.col,←he,LinearMap.finrank_range_of_inj hi]
  rfl
theorem wedge_good (E : Type) [Field E] (s v : ℕ) : Good (wedge E s v) :=
  box_good ..
theorem wedge_ample (hv : 1 ≤ v) (hs : v ≤ s) : Ample (wedge E s v) :=
  ample_coords (box_one threeSlots)
    (box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega))
theorem wedge_degree [Infinite E] (hv : 1 ≤ v) (hs : v ≤ s) (hd : dim P ≤ 2) :
    mixed P [wedge E s v,wedge E s v] =
      2*coeff ((double hv hs).chart E) P 2 := by
  have hh := pure_symbol P (wedge_good E s v) (wedge_ample hv hs) hd
  let G := (double hv hs).chart E
  have hx : (affineHilbertPolynomial (G.pull P)).natDegree ≤ 2 := (G.dimension P).trans_le hd
  have h : ∀ᶠ m : ℕ in Filter.atTop, (affineHilbertPolynomial (G.pull P)).eval (m:ℚ) =
      ((col P ((wedge E s v)^m):ℤ):ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial (G.pull P)] with m hm
    rw [hm,←wedge_rank hv hs,Int.cast_natCast]
  have ht := coeff_agree hx h hh
  rw [show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat] at ht
  exact ht
end Dew71
end
end

/- AtlasDewVolume71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
section Area
variable [Infinite E] {d : ℕ} {f : MvPolynomial (Fin 3) E}
local notation "botD" => (⊥ : Ideal (MvPolynomial (Fin 3) E))
theorem wedge_volume (hw : 1 ≤ w) (hd : w ≤ d) :
    mixed botD [wedge E d w,wedge E d w,wedge E d w] = 6*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botD ≤ 3 := by simp
  have hh := pure_symbol botD (wedge_good E d w) (wedge_ample hw hd) hx
  have hv := (VolumeLaw.box (D:=2*d) (m:=w) zeroS (fun i => Fin.elim0 i)
    (by omega) (by omega)).lead
  simp only [Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
  have he : (fun i => col botD ((wedge E d w)^i)) =
      fun i : ℕ => (((i*(w)+1)^2 * (i*(2*d-w)+1) : ℕ) : ℤ) := by
    funext i
    have := ((wedge_good E d w).pow i).2
    rw [col_bot,wedge,boxSpace_rank threeSlots E (m:=w) (by omega)]
    simp
  rw [he] at hh
  change (symbol botD (List.replicate 3 (wedge E d w)):ℚ) = _
  rw [← hv.unique hh,Int.cast_natCast]
  norm_num [Nat.cast_sub (show w ≤ 2*d by omega),Nat.factorial]
  ring
theorem wedge_cut (hw : 1 ≤ w) (hd : w ≤ d) (hf : f ≠ 0)
    (he : f ∈ boxSpace threeSlots E d w zeroS) :
    mixed (Ideal.span {f}) [wedge E d w,wedge E d w] ≤ 3*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botD ≤ 2+1 := by simp
  have hd' : 2*w ≤ 2*d := by omega
  have hs := box_sharp threeSlots hd' zeroS hf
  change Sharp (wedge E d w) _ _ at hs
  have hq := hs.symbol (wedge_ample hw hd) (wedge_good E d w) (envelope_good threeSlots f) hx
  have hu : (envelope threeSlots f)^2 ≤ wedge E d w := by
    rw [wedge]
    intro u h
    exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 2 h)
  have hl := ProperList.replicate (wedge_good E d w) 2
  have hm := mixed_mono hl hx ((envelope_good threeSlots f).pow 2) (wedge_good E d w) hu
  rw [mixed_pow hl hx (envelope_good threeSlots f) 2] at hm
  have ha := wedge_volume (E:=E) hw hd
  change mixed botD (List.replicate 3 (wedge E d w)) = _ at ha
  change _ ≤ mixed botD (List.replicate 3 (wedge E d w)) at hm
  rw [ha,mixed,hq] at hm
  change (symbol (Ideal.span {f}) (List.replicate 2 (wedge E d w)):ℚ) ≤ _
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm]
/-- Only the envelope of the equation needs the extra ordinary degree.
The two chart factors can both drop one unit before doubling. -/
theorem wedge_step (E : Type) [Field E] (hd : w ≤ d) :
    wedge E (d+1) w = wedge E d w * wedge E 1 0 := by
  have he : box threeSlots (2*(d+1)) (2*w) zeroS =
      box threeSlots (2*d) (2*w) zeroS + box threeSlots (2*1) (2*0) zeroS := by
    ext x
    rw [Set.mem_add]
    constructor
    · rintro ⟨hu,hv,_⟩
      change x 0 + x 1 + x 2 ≤ 2*(d+1) at hu
      change x 1 + 2*x 2 ≤ 2*w at hv
      let y : Fin 3 →₀ ℕ := Finsupp.single 0 (min (x 0) 2)
      have h0 : y 0 = min (x 0) 2 := by simp [y]
      have h1 : y 1 = 0 := by simp [y]
      have h2 : y 2 = 0 := by simp [y]
      have hy : y ≤ x := by intro i; fin_cases i <;> simp [y]
      refine ⟨x-y,⟨?_,?_,fun i => Fin.elim0 i⟩,y,⟨?_,?_,fun i => Fin.elim0 i⟩,tsub_add_cancel_of_le hy⟩
      · change (x-y) 0 + (x-y) 1 + (x-y) 2 ≤ 2*d
        simp only [Finsupp.tsub_apply]
        omega
      · change (x-y) 1 + 2*(x-y) 2 ≤ 2*w
        simp only [Finsupp.tsub_apply]
        omega
      · change y 0 + y 1 + y 2 ≤ 2*1
        omega
      change y 1 + 2*y 2 ≤ 2*0
      omega
    · rintro ⟨u,⟨hu,hv,_⟩,v,⟨hx,hy,_⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Fin.elim0 i⟩
  simp only [wedge,boxSpace,he,restrictSupport_add]

theorem third_gain {spaceU spaceV spaceZ : Submodule E (MvPolynomial (Fin 3) E)}
    (hu : Good spaceU) (hv : Good spaceV) (hz : Good spaceZ) (h : spaceU ≤ spaceV) (he : spaceV = spaceU*spaceZ) :
    2*mixed botD [spaceV,spaceU,spaceU] ≤ mixed botD [spaceV,spaceV,spaceV]+mixed botD [spaceU,spaceU,spaceU] := by
  have h3 : dim botD ≤ 3 := by simp
  have pl {spaceX spaceY : Submodule E (MvPolynomial (Fin 3) E)} (hx : Good spaceX) (hy : Good spaceY) :
      ProperList [spaceX,spaceY] := (ProperList.replicate hy 1).cons hx
  have swap {spaceX spaceY spaceT : Submodule E (MvPolynomial (Fin 3) E)} (hx : Good spaceX) (hy : Good spaceY) (ht : Good spaceT) :
      mixed botD [spaceX,spaceY,spaceT] = mixed botD [spaceY,spaceX,spaceT] :=
    mixed_perm ((pl hy ht).cons hx) h3 (List.Perm.swap _ _ _)
  have cyc {spaceX spaceY spaceT : Submodule E (MvPolynomial (Fin 3) E)} (hx : Good spaceX) (hy : Good spaceY) (ht : Good spaceT) :
      mixed botD [spaceX,spaceY,spaceT] = mixed botD [spaceT,spaceY,spaceX] :=
    mixed_perm ((pl hy ht).cons hx) h3 (List.reverse_perm [spaceX,spaceY,spaceT]).symm
  have inc {spaceX spaceY : Submodule E (MvPolynomial (Fin 3) E)} (hx : Good spaceX) (hy : Good spaceY) :
      mixed botD [spaceU,spaceX,spaceY] ≤ mixed botD [spaceV,spaceX,spaceY] := mixed_mono (pl hx hy) h3 hu hv h
  have add {spaceX spaceY : Submodule E (MvPolynomial (Fin 3) E)} (hx : Good spaceX) (hy : Good spaceY) :
      mixed botD [spaceV,spaceX,spaceY] = mixed botD [spaceU,spaceX,spaceY]+mixed botD [spaceZ,spaceX,spaceY] := by
    rw [he]; exact mixed_mul (pl hx hy) h3 hu hz
  have h₁ : mixed botD [spaceV,spaceU,spaceU] ≤ mixed botD [spaceU,spaceV,spaceV] := by
    rw [cyc hv hu hu]
    exact (inc hu hv).trans_eq (swap hv hu hv)
  have h₂ : mixed botD [spaceZ,spaceU,spaceU] ≤ mixed botD [spaceZ,spaceV,spaceV] := by
    have hh : mixed botD [spaceZ,spaceU,spaceU] ≤ mixed botD [spaceZ,spaceV,spaceU] := by
      rw [swap hz hu hu,swap hz hv hu]
      exact inc hz hu
    apply hh.trans
    rw [cyc hz hv hu,cyc hz hv hv]
    exact inc hv hz
  linarith only [h₁,h₂,add hu hu,add hv hv]

theorem wedge_extra (hw : 1 ≤ w) (hd : w ≤ d) (hf : f ≠ 0)
    (he : f ∈ boxSpace threeSlots E (d+1) w zeroS) :
    mixed (Ideal.span {f}) [wedge E d w,wedge E d w] ≤ 3*(w:ℚ)^2*(2*d+1-w) := by
  have hx : dim botD ≤ 2+1 := by simp
  have hs := box_sharp threeSlots (by omega : 2*w ≤ 2*d) zeroS hf
  change Sharp (wedge E d w) _ _ at hs
  have hq := hs.symbol (wedge_ample hw hd) (wedge_good E d w) (envelope_good threeSlots f) hx
  have hu : (envelope threeSlots f)^2 ≤ wedge E (d+1) w := by
    rw [wedge]
    intro u h
    exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 2 h)
  have hl := ProperList.replicate (wedge_good E d w) 2
  have hm := mixed_mono hl hx ((envelope_good threeSlots f).pow 2) (wedge_good E (d+1) w) hu
  rw [mixed_pow hl hx (envelope_good threeSlots f) 2] at hm
  have hg := third_gain (wedge_good E d w) (wedge_good E (d+1) w) (wedge_good E 1 0)
    (box_incl threeSlots (by omega) le_rfl (fun _ => le_rfl)) (wedge_step E hd)
  rw [wedge_volume hw (by omega : w ≤ d+1),wedge_volume hw hd] at hg
  change _ ≤ mixed botD [wedge E (d+1) w,wedge E d w,wedge E d w] at hm
  simp only [mixed,hq] at hm
  change (symbol (Ideal.span {f}) [wedge E d w,wedge E d w]:ℚ) ≤ _
  push_cast at hg hm
  rw [mixed] at hg
  linarith only [hm,hg]
end Area
end Dew71
end
end

/- AtlasDewCharge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem total_equal (R : MvPolynomial (Fin 3) E) :
    wt (jetF threeSlots) R = R.totalDegree := by
  unfold wt MvPolynomial.totalDegree
  apply Finset.sup_congr rfl
  intro x _
  rw [←ordinary_sum]
  rw [Finsupp.weight_eq_sum,Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp
theorem full_area [Infinite E] (hp : Prime R) (hv : 1 ≤ v)
    (hw : WeightCap Fin.val v R) :
    2*coeff ((double hv (le_max_right R.totalDegree v)).chart E) (Ideal.span {R}) 2 ≤
      3*(v:ℚ)^2*(2*max (R.totalDegree:ℚ) v-v) := by
  have hd := prime_first (Ideal.isPrime_span_singleton_of_prime hp)
    hp.ne_zero (Ideal.mem_span_singleton_self R)
  rw [←wedge_degree hv (le_max_right ..) hd,←Nat.cast_max]
  apply wedge_cut hv (le_max_right ..) hp.ne_zero
  rw [box_mem,total_equal]
  exact ⟨le_max_left ..,Finset.sup_le fun x hx => by rw [←index_sum];exact hw _ hx,
    fun i => Fin.elim0 i⟩
theorem double_duty [Infinite E] (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree)
    (hm : R.totalDegree ≤ 204) (hl : v ≤ 2*R.totalDegree) :
    Duty (double hv (le_max_right R.totalDegree v)) d R v := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  refine ⟨rfl,rfl,rfl,Nat.mul_le_mul_left _ (le_max_right ..),hv,hc,ht,hm,hp,Nat.succ.inj hd,
    ?_,?_,(full_area hp hv hw).trans ?_⟩
  · exact Implicit.small _ _ _ _ _ (after_one 2) (WeightCap.of_total (le_refl R.totalDegree))
      (by change 1 ≤ 2 * max R.totalDegree v;omega)
      (by change 2*(R.totalDegree-1)+0 ≤ 2 * max R.totalDegree v;omega)
  · exact Implicit.small _ _ _ _ _ (after_index 2) hw (Nat.zero_le _)
      (by change 2*(v-2)+1 ≤ 2*v;omega)
  have hx : 2*max (R.totalDegree:ℚ) v-v ≤ 2*R.totalDegree := by
    have hq : (v:ℚ) ≤ 2*R.totalDegree := by exact_mod_cast hl
    rcases le_total (R.totalDegree:ℚ) v with h|h
    · rw [max_eq_right h];linarith
    rw [max_eq_left h];linarith
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (v:ℚ))]
theorem inner_area [Infinite E] (hp : Prime R) (hv : 1 ≤ v)
    (hw : WeightCap Fin.val v R) (hl : v < R.totalDegree) :
    2*coeff ((double hv (show v ≤ R.totalDegree-1 by omega)).chart E) (Ideal.span {R}) 2 ≤
      3*(v:ℚ)^2*(2*((R.totalDegree-1:ℕ):ℚ)+1-v) := by
  have hd := prime_first (Ideal.isPrime_span_singleton_of_prime hp)
    hp.ne_zero (Ideal.mem_span_singleton_self R)
  rw [←wedge_degree hv (show v ≤ R.totalDegree-1 by omega) hd]
  apply wedge_extra hv (by omega) hp.ne_zero
  rw [box_mem,total_equal]
  exact ⟨by omega,Finset.sup_le fun x hx => by rw [←index_sum];exact hw _ hx,
    fun i => Fin.elim0 i⟩
theorem inner_duty [Infinite E] (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree)
    (hm : R.totalDegree ≤ 204) (hl : v < R.totalDegree) :
    Duty (double hv ((show v ≤ R.totalDegree-1 by omega))) d R v := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  refine ⟨rfl,rfl,rfl,Nat.mul_le_mul_left _ (show v ≤ R.totalDegree-1 by omega),hv,hc,ht,hm,hp,Nat.succ.inj hd,
    ?_,?_,(inner_area hp hv hw hl).trans ?_⟩
  · exact Implicit.small _ _ _ _ _ (after_one 2) (WeightCap.of_total (le_refl R.totalDegree))
      (by change 1 ≤ 2 * (R.totalDegree-1);omega)
      (by change 2*(R.totalDegree-1)+0 ≤ 2 * (R.totalDegree-1);omega)
  · exact Implicit.small _ _ _ _ _ (after_index 2) hw (Nat.zero_le _)
      (by change 2*(v-2)+1 ≤ 2*v;omega)
  have hh : 2*((R.totalDegree-1:ℕ):ℚ)+1-v ≤ 2*R.totalDegree := by
    rw [Nat.cast_sub ht]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℚ) v]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (v:ℚ))]
end Dew71
end
end

/- AtlasDewBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open Iris71 Iris71.Geo Iris71.Dual
theorem Window.more (w : Window f a) : ChartWindow f (a+220) := by
  rcases w with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · exact Or.inl ⟨h,rfl⟩
  · exact Or.inr (Or.inl ⟨h,rfl⟩)
  exact Or.inr (Or.inr ⟨h,rfl⟩)
theorem Window.apportion {U L : ℚ} (w : Window f a) (hu : 0 ≤ U)
    (hc : 10060*U ≤ 10000*L) :
    (↑(a+220:ℕ):ℚ)*((↑(a+220:ℕ):ℚ)+1)*U ≤ (a:ℚ)*(a+1)*L := by
  have ha : (75184:ℚ) ≤ a := by exact_mod_cast w.allow
  have hh : 10000*((a:ℚ)+220)*(a+220+1) ≤ 10060*a*(a+1) := by
    nlinarith only [ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) a)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hh hu,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (a:ℚ)*(a+1) by positivity)]

theorem RegularPacket.bill (p : RegularPacket k f j ι d R T) (w : Window f a)
    (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40) (hw : WeightCap Fin.val v R)
    (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204) (hl : v ≤ 2*R.totalDegree)
    (hi : Iris71.Link.jet θ R.totalDegree v ≤ c) (hmax : c < 11) :
    (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(4*c^3/V^2) := by
  obtain ⟨b⟩ := f.basis
  have hidx : Iris71.Link.Index (R.totalDegree:ℚ) v := ⟨by positivity,by exact_mod_cast hl⟩
  rcases le_or_gt R.totalDegree v with hs | hs
  · have hh := p.count (double_duty hp hv hc hw ht hm hl) w.more b
    have hu := full_area hp hv hw
    have hs' : (R.totalDegree:ℚ) ≤ v := by exact_mod_cast hs
    rw [max_eq_right hs'] at hu
    refine hh.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (w.apportion ?_ ?_))
    · have h : 0 ≤ (v:ℚ) := by positivity
      have h₀ : 0 ≤ 2*(v:ℚ)-v := by linarith
      positivity
    have h₀ := mul_nonneg Dual.slope.ap.le hidx.pos
    have h₁ := pow_le_pow_left₀ h₀ ((hidx.jet_ge Dual.slope).trans hi) 3
    have h₂ := pow_nonneg hidx.pos 3
    norm_num [V,θ,Iris71.Plane.a] at h₁ ⊢
    linarith only [h₁,h₂]
  have hh := p.count (inner_duty hp hv hc hw ht hm hs) w.more b
  have hu := inner_area hp hv hw hs
  rw [Nat.cast_sub ht] at hu
  push_cast at hu
  have hx : (v:ℚ) < R.totalDegree := by exact_mod_cast hs
  have hy : (R.totalDegree:ℚ) ≤ 204 := by exact_mod_cast hm
  have hz : (1:ℚ) ≤ v := by exact_mod_cast hv
  refine hh.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (w.apportion ?_ ?_))
  · have h₀ : 0 ≤ 2*((R.totalDegree:ℚ)-1)+1-v := by linarith
    positivity
  have hx' : (v:ℚ)+1 ≤ R.totalDegree := by exact_mod_cast hs
  have hm' : (v:ℚ) ≤ R.totalDegree-(1:ℚ)/2 := by linarith
  have idx : Iris71.Link.Index (R.totalDegree-(1:ℚ)/2) v :=
    ⟨hidx.pos,by linarith⟩
  have hle : Iris71.Link.jet θ (R.totalDegree-(1:ℚ)/2) v ≤ 9976/10000*c := by
    norm_num [Iris71.Link.jet,Iris71.Link.c,θ] at hi ⊢
    linarith only [hi,hmax]
  have h := Ruling.stage_arithmetic idx hle
  rw [max_eq_left hm'] at h
  have hn := pow_nonneg ((hidx.jet_nn Dual.slope).trans hi) 3
  norm_num [V] at h ⊢
  linarith only [h,hn]
end Dew71
end
end

/- AtlasDewDecode71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
open ProximityPrize.Benchmark
def pulse (P : Polynomial k) (i : Coord) := Polynomial.derivative^[i.val] P
def fieldJet (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (f : Family) (z : K) (i : Coord) := algebraMap (Polynomial k) E (pulse ((f.g z).map ρ) i)
theorem field_aligned (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) (z : K) :
    Aligned d (fieldJet E ρ f z) 2 := by
  intro i hi
  rw [fieldJet,hd]
  exact congrArg ν (Function.iterate_succ_apply' Polynomial.derivative _ _).symm
theorem sample_init (ρ : K →+* k) (f : Family) (z : K) :
    fieldJet E ρ f z 0 =
      (translate ((lifted E).comp ρ) (ν Polynomial.X) (f.g z)).coeff 0 := by
  rw [translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
  rfl
theorem sample_inj (ρ : K →+* k) (f : Family) :
    Set.InjOn (fun z => fieldJet E ρ f z 0) (f.labels : Set K) := by
  intro x hx y hy he
  exact f.inj hx hy
    (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem sample_fresh (ρ : K →+* k) (i : Koala73.Protocol.I) :
    nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i ≠ 0 := by
  intro he
  exact Polynomial.X_ne_C (ρ (P1.node i))
    (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
theorem sample_char (n : ℕ) (hn : n+1 < precision) : (n+1:E) ≠ 0 := by
  rw [←Nat.cast_add_one]
  exact fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n)
    (hn.trans (by decide : precision < 2130706433)) ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem sample_data (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) :
    JetData f ((lifted E).comp ρ) (ν Polynomial.X) d (fieldJet E ρ f)
      f.labels 2 precision :=
  ⟨fun c => hd.constant (ρ c),hd.var,sample_char (E:=E),sample_fresh (E:=E) ρ,Subset.rfl,
    sample_inj ρ f,fun z _ => sample_init ρ f z,fun z _ => field_aligned ρ hd f z⟩
theorem regular_make (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) (hs : T ⊆ f.labels)
    (hh : ShortEq k R) (hz : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0)
    (he : ∀ z ∈ T,eval (fieldJet E ρ f z) (pderiv 2 R) ≠ 0) :
    RegularPacket k f (fieldJet E ρ f) ((lifted E).comp ρ) d R T := by
  refine ⟨(sample_data ρ hd f).sub hs le_rfl,
    fun z h => (field_aligned ρ hd f z).full_regular (hz z h) (he z h),?_,⟨ρ,rfl⟩,hd,hh⟩
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [aeval_eq_eval,map_mul,hz z h,zero_mul]
end Dew71
end
end

/- AtlasDewLocalize71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Raw
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h
theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]
theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega
theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp
def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))
theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..
theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,ih',
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]
theorem flip_ne (h : H ≠ 0) : flip H ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←flip_coeff,he]
  simp
theorem flip_bound : (flip H).natDegree ≤ n ↔ ∀ a, (H.coeff a).natDegree ≤ n := by
  constructor
  · intro h a
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [←flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)];rfl
  intro h
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext a
  rw [flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt ((h a).trans_lt hi)];rfl
theorem flip_le (h : F ≠ 0) (hd : H ∣ F) :
    (flip H).natDegree ≤ (flip F).natDegree :=
  Polynomial.natDegree_le_of_dvd (map_dvd flip hd) (flip_ne h)
end Dew71.Raw
end
end
end UnitFrost092

section UnitFrost093
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPrimitive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
  refine ⟨Z₁,1500,668296000,⟨?_,?_⟩,by decide,rfl⟩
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
theorem row_deg {P : Polynomial k} (hp : P.natDegree ≤ 136587) (u : Table k n m) :
    (eval (pulse P) (expand k n m u)).natDegree ≤ m+136587*n := by
  obtain ⟨ht,h⟩ := expand_spec u
  conv => lhs;rw [(expand k n m u).as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  have h₁ : x.degree ≤ n := (le_totalDegree hx).trans ht
  have h₂ := Raw.flip_bound.mp h x
  refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (show
    ((expand k n m u).coeff x).natDegree + 136587*x.degree ≤ m+136587*n by omega))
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
abbrev colValues (k : Type) [Field k] (n m : ℕ) := Polynomial.degreeLT k (m+136587*n+1)
instance valueFinite (k : Type) [Field k] (n m : ℕ) :
    Module.Finite k (colValues k n m) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k _).toLinearMap
    (Polynomial.degreeLTEquiv k _).injective
theorem value_dim (k : Type) [Field k] (U : Type) [Fintype U] (n m : ℕ) :
    finrank k (U → colValues k n m) = Fintype.card U * (m+136587*n+1) := by
  rw [Module.finrank_pi_fintype]
  simp only [colValues,(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,
    Fintype.card_fin,sum_const,smul_eq_mul,card_univ]
def read (P : Polynomial k) (hp : P.natDegree ≤ 136587) (n m : ℕ) :
    Table k n m →ₗ[k] colValues k n m :=
  let L := ((aeval (pulse P)).toLinearMap.restrictScalars k).comp (expand k n m)
  L.codRestrict (colValues k n m) (by
    intro u
    change aeval (pulse P) (expand k n m u) ∈ Polynomial.degreeLT k _
    rw [aeval_eq_eval,Polynomial.mem_degreeLT]
    by_cases h : eval (pulse P) (expand k n m u) = 0
    · rw [h,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le (row_deg hp u)))
theorem pick (x : U → Polynomial k) (hx : ∀ i,(x i).natDegree ≤ 136587)
    (h : Fintype.card U * (m+136587*n+1) < (n+3).choose 3 * (m+1)) :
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
    Fintype.card U * (600000000+136587*500+1) < (500+3).choose 3 * (600000000+1) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
theorem auxiliary (hr : R ≠ 0) (ht : R.totalDegree ≤ 204)
    (hs : T ⊆ f.labels) (he : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0) :
    ∃ G : MvPolynomial Coord (Polynomial k), G ≠ 0 ∧ G.totalDegree ≤ 500 ∧
      (Raw.flip G).natDegree ≤ 600000000 ∧
      ∀ z ∈ T,eval (fieldJet E ρ f z) (toE G) = 0 := by
  obtain ⟨U,hU,z,hz,hh⟩ := select_rows hr ht he
  let y (i : U) := (f.g (z i)).map ρ
  have hy (i : U) : (y i).natDegree ≤ 136587 := by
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
theorem field_bound (w : Window f a) (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204)
    (hl : v ≤ 2*R.totalDegree) (hi : Iris71.Link.jet θ R.totalDegree v ≤ c) (hmax : c < 11)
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
  exact q.bill w hn hv hc hu (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) hmax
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
end UnitFrost093

section UnitRevisedStone
set_option autoImplicit false
/- AtlasStaticRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem static_limit (hf : staticFee slots (fromJet f) ≤ 247000) : f.totalDegree < p7000 := by
  have hh := (static_width_bound f).trans hf
  have hk : (f.totalDegree:ℚ) < 2130706433 := by
    norm_num [Link.c,θ] at hh
    linarith
  exact_mod_cast hk
theorem partial_free (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000) :
    pderiv 2 f ∉ Ideal.span {f} := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  rw [Ideal.mem_span_singleton]
  exact fun h => (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem large_stage (hw : 0 < degreeOf 2 f) :
    mixed (Ideal.span {f}) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      16*staticFee slots (fromJet f)^3/Dual.V^2 := by
  have hn : f ≠ 0 := by rintro rfl;simp at hw
  apply (stage_cut (depth_live hw) (le_max_right ..) hn (depth_mem f)).trans
  rw [Nat.cast_max,depth_fee]
  exact stage_arithmetic (depth_index f) le_rfl
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneJet71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
abbrev RawJet := MvPolynomial (Fin 3) BaseField
def rawPart (i : Fin 5) : Fin 3 := if h : i.val < 3 then ⟨i.val,h⟩ else 0
theorem retract (f : JetRing) : rename rawPart (fromJet f) = f := by
  have he : rawPart ∘ xSlot slots = id := by funext i;fin_cases i <;> rfl
  rw [fromJet,rename_rename,he,rename_id];rfl
theorem jet_prime (hp : Prime (fromJet f)) : Prime f := by
  apply Dew71.descend_prime fromJet.toRingHom hp
  intro q hq
  have hh : rename rawPart (fromJet f) ∣ rename rawPart (fromJet q) := map_dvd _ hq
  rwa [retract,retract] at hh
theorem raw_exists (he : includeRaw H = fromJet f) : ∃ A : RawJet,wide₃ A = f := by
  refine ⟨rename rawPart H,?_⟩
  rw [map_rename]
  change rename rawPart (includeRaw H) = _
  rw [he,retract]
def pj (g : Decoders) (s z : K) : Fin 3 → BaseField := physicalPoint g s z ∘ xSlot slots
theorem jet_eval (A : RawJet) :
    aeval (jets g s z) (wide₃ A) = algebraMap BaseField Ω (eval (pj g s z) A) := by
  rw [aeval_eq_eval,map_eval]
  rfl
theorem two_base : (2:BaseField) ≠ 0 := by
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by decide : 2 < 2130706433)
    ((CharP.cast_eq_zero_iff BaseField 2130706433 2).mp (by simpa using h))
theorem field_pj (hD : D.g = g) (s z : K) :
    Dew71.fieldJet BaseField ρ₀ D z = fun i => Dew71.stepSize 2 i * pj g s z i := by
  subst g
  funext i
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  change bX (liftPoly (D.g z)).derivative.derivative = 2 * bX (Polynomial.hasseDeriv 2 _)
  rw [←two_mul_hasse2,map_mul,map_ofNat]
theorem adjusted_eval (hD : D.g = g) (s z : K) (A : RawJet) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = eval (pj g s z) A := by
  rw [Dew71.adjust_eval,field_pj hD s z]
  have he : (fun i => Dew71.stepSize x₀ i * (Dew71.stepSize 2 i * pj g s z i)) = pj g s z := by
    funext i
    rw [←mul_assoc]
    unfold Dew71.stepSize
    split <;> simp [two_base]
  rw [he]
theorem adjusted_zero (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) f = 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = 0 := by
  rw [adjusted_eval hD s z]
  rwa [←hA,jet_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hz
theorem adjusted_deriv (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (pderiv 2 (Dew71.adjust x₀ A)) ≠ 0 := by
  rw [Dew71.adjust_deriv,map_mul,eval_C,adjusted_eval hD s z]
  rw [←hA,pderiv_map,jet_eval] at hz
  exact mul_ne_zero (inv_ne_zero two_base) (fun h => hz (by rw [h,map_zero]))
theorem proper_lift (hD : D.g = g) (s : K) (hA : wide₃ A = f)
    (he : Dew71.ProperThrough (Dew71.adjust x₀ A) (Dew71.fieldJet BaseField ρ₀ D) Γ) :
    ∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0 := by
  obtain ⟨Q,hq,hd,hu⟩ := he
  refine ⟨wide₃ (Dew71.adjust 2 Q),?_,?_,?_⟩
  · rw [←hA]
    intro h
    have hh := map_dvd (Dew71.adjust x₀) (Dew71.descend_dvd h)
    rw [Dew71.adjust_inverse (mul_inv_cancel₀ two_base)] at hh
    exact hq hh
  · rwa [Dew71.base_total,Dew71.adjust_total (mul_inv_cancel₀ two_base)]
  intro z hz
  have hh := hu z hz
  rw [field_pj hD s z] at hh
  rw [jet_eval,Dew71.adjust_eval,hh,map_zero]
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRegular71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem short_limits (hf : staticFee slots (fromJet f) < 11) :
    f.totalDegree ≤ 204 ∧ depth f ≤ 40 := by
  have h₁ := (static_width_bound f).trans_lt hf
  rw [depth_fee] at hf
  have h₂ := ((depth_index f).jet_ge Dual.slope).trans_lt hf
  norm_num [Link.c,Plane.a,θ] at h₁ h₂
  have h₃ : (f.totalDegree:ℚ) < 205 := by linarith only [h₁]
  have h₄ : (depth f:ℚ) < 41 := by linarith only [h₂]
  have he : f.totalDegree < 205 := by exact_mod_cast h₃
  have he' : depth f < 41 := by exact_mod_cast h₄
  omega
theorem adjust_weights (hA : wide₃ A = f) :
    WeightCap Fin.val (depth f) (Dew71.adjust x₀ A) := by
  intro x hx
  rw [Dew71.index_sum]
  exact le_sup (f:=idxF threeSlots)
    (show x ∈ f.support by rw [←hA,Dew71.base_support];exact Dew71.adjust_support _ _ hx)
theorem regular_fork (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0) ∨
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  obtain ⟨A,hA⟩ := raw_exists he
  obtain ⟨ht,hu⟩ := short_limits hf
  have hq : Prime A := Dew71.base_prime (F:=Ω) (by rwa [hA])
  have hq' := Dew71.adjust_prime (inv_mul_cancel₀ two_base) hq
  have hd : (Dew71.adjust x₀ A).totalDegree = f.totalDegree := by
    rw [Dew71.adjust_total (inv_mul_cancel₀ two_base),←hA,Dew71.base_total]
  have h₁ : 1 ≤ f.totalDegree := hv.trans_le (degreeOf_le_totalDegree ..)
  have h₂ := depth_limit f
  letI : Infinite BaseField := Infinite.of_injective bX (IsFractionRing.injective ..)
  have h₃ := Dew71.field_bound hw hq' (depth_live hv) hu (adjust_weights hA)
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (c:=staticFee slots (fromJet f))
    (by rw [depth_fee,hd]) hf hs
    (fun z h => adjusted_zero hD hA (hz z h))
    (fun z h => adjusted_deriv hD hA (hb z h))
  exact h₃.imp_left (proper_lift hD s hA)
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneVisible71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
variable {Q : JetRing}
theorem stage_in (hv : 1 ≤ w) (hd : w ≤ d) (hq : Q.totalDegree ≤ 500) :
    Q ∈ (stage d w)^500 := by
  have hu (i : Fin 3) : MvPolynomial.X i ∈ stage d w := by
    rw [stage_box]
    exact box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega) _
  exact Dew71.tile_map (stage d w) (AlgHom.id Ω JetRing) (stage_good d w).1 hu hq
theorem surf_dim (hp : Prime f) : dim (Ideal.span {f}) = 2 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_fin] at hd
  exact Nat.succ.inj hd
theorem jet_sites (hz : ∀ z ∈ Γ, aeval (jets g s z) f = 0) :
    ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω (Ideal.span {f}) := by
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul,hz z h,zero_mul]
theorem visible_proper (hp : Prime f) (hw : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet e) (hc : Bound H (extent f) (depth f) ![0,0])
    (hq : ¬f ∣ Q) (hd : Q.totalDegree ≤ 500) (hm : e = f ∨ e = Q)
    (hg : Agreement g s t h) (hh : h ≤ 5516) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0)
    (ht : ∀ z ∈ Γ,aeval (jets g s z) Q = 0)
    (hv : ∀ z ∈ Γ,visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 65866*500*(16*staticFee slots (fromJet f)^3/V^2) := by
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have hn := surf_dim hp
  have hu : Q ∉ Ideal.span {f} := fun he => hq (Ideal.mem_span_singleton.mp he)
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hi hu hn
  let M := stage (extent f) (depth f)
  have hgood : Good M := stage_good ..
  have hl : ProperList [M] := by simpa [ProperList] using hgood
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc' : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65866 * mixed I [M] := by
    intro I h
    obtain ⟨hi',hj,hq',hd'⟩ := hL.has I h
    apply visible_curve hw' he' he hc hi' hd' _ hg hh hs hv
    rcases hm with rfl|rfl
    · exact hj (Ideal.mem_span_singleton_self _)
    exact hq'
  have hh' := mass_cut hL hl rfl (hgood.pow 500) (stage_in hw' he' hd) hc' (by norm_num)
    (fun z h => thick_one.mpr (ht z h))
  rw [Nat.cast_one,one_mul,mixed_pow hl hn.le hgood,Nat.cast_ofNat] at hh'
  have hb := mass_card hi hn (jet_sites hz)
  have h₁ : mixed (Ideal.span {f}) [M,M] ≤ 16*staticFee slots (fromJet f)^3/V^2 :=
    large_stage hw
  linarith only [h₁,hb,hh']
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStonePrice71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
def trimRate (a : ℕ) := ((a:ℚ)*(a+1)+500000)*4/V^2
theorem size_floor (hw : 0 < degreeOf 2 f) : (1:ℚ) ≤ f.totalDegree := by
  exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem trim_nums {b x u v : ℚ} (ha : 75184 ≤ a) (hb : 1 ≤ b)
    (he : Link.c θ*b ≤ x)
    (h : (u ≤ 65866/4*(16*x^3/V^2) + b^2 ∧ v ≤ a*(a+1:ℚ)*(4*x^3/V^2)) ∨
       (u ≤ 548792*b^2 ∧ v ≤ 65866*500*(16*x^3/V^2))) :
    u + v ≤ trimRate a*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (5650000000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hn : 0 ≤ x := (mul_nonneg (Link.c_pos Dual.slope).le (zero_le_one.trans hb)).trans he
  have hr := mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
  norm_num [trimRate,Link.c,θ,V] at hh h ⊢
  rcases h with h | h <;> linarith only [h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem proper_num {x : ℚ} (ha : 75184 ≤ a) (hx : 0 ≤ x) :
    65866*500*(16*x^3/V^2) ≤ a*(a+1:ℚ)*(4*x^3/V^2) := by
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (65866*2000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*x^3/V^2 by positivity)
  exact le_trans (le_of_eq (by ring)) hh
theorem regular_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hg : Agreement g s D.labels h) (hh : h ≤ 5516)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
  · have ht' : ∀ z ∈ Γ,visible f (jets g s z) := fun z h => ⟨1,hb z h⟩
    exact (visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
      (proper_num hw.allow (area_pos ..))
  exact hu
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRaw71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem raw_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f) (hg : Agreement g s D.labels h) (hh : h ≤ 5516)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := aeval (jets g s z) (pderiv 2 f) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hw' := depth_live hv
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit (hf.le.trans (by norm_num))
  have hn := partial_free hv hc
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have ht : ∀ z ∈ U, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0 := by
    intro z h
    rw [he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval]
    exact (mem_filter.mp h).2
  have hl₀ := singular_price hw' he' he (static_bound he) hi (surf_dim hp) rfl hn hc hg hh
    (hU.trans hs) (fun z h => jet_sites hz z (hU h)) ht
  have hl₁ := regular_price hD (hW.trans hs) hw hf hp hv he hg hh
    (fun z h => hz z (hW h)) (fun z h => (mem_filter.mp h).2)
  have hm := hl₀.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (large_stage hv) (show (0:ℚ) ≤ 65866/4 by norm_num)) _)
  refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
    (Or.inl ⟨hm,hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFlat71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem plane_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hw : degreeOf 2 e = 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) e = 0) :
    (Γ.card:ℚ) ≤ 548792*(e.totalDegree:ℚ)^2 := by
  have hn : fromJet e ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
  have hw' : degreeOf 2 (fromJet e) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) e) = 0
    rwa [degreeOf_rename_of_injective jet_inj]
  rw [←jet_width e]
  exact static_plane_count72 hg hh hs hn hw' (fixed_jet e) (by rwa [jet_width])
    (fun z h => by rw [partials_eval];exact hz z h)
theorem partial_terminal (he : e ≠ 0) (hd : e.totalDegree < p7000) :
    ∃ i, partials e i ≠ 0 ∧ degreeOf 2 (partials e i) = 0 ∧
      (partials e i).totalDegree ≤ e.totalDegree := by
  induction heq₀ : e.totalDegree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hu : degreeOf 2 e = 0
    · exact ⟨0,he,hu,heq₀.le⟩
    have hn : pderiv 2 e ≠ 0 :=
      pderiv_ne_zero_of_natCast_ne_zero _ _
        (nat_ne (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
    have hp := partial_smaller hn
    obtain ⟨i,hi,hj,hk⟩ := ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
    have heq (m : ℕ) : partials e (m+1) = partials (pderiv 2 e) m := by
      induction m with
      | zero => rfl
      | succ m h => exact congrArg (pderiv 2) h
    exact ⟨i+1,by rw [heq];exact hi,by rw [heq];exact hj,
      by rw [heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem missing_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,¬ visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 548792*(e.totalDegree:ℚ)^2 := by
  obtain ⟨i,hi,hj,hk⟩ := partial_terminal he hd
  refine (plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
  · intro z h
    exact not_ne_iff.mp (fun hn => hz z h ⟨i,hn⟩)
  gcongr
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneDescent71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem extract_fixed (l : Lift (fromJet f) H) : ∃ e : JetRing, includeRaw H = fromJet e := by
  have hv (i : Fin 5) (h : degreeOf i (fromJet f) = 0) : degreeOf i (includeRaw H) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh : Fixed (includeRaw H) := ⟨hv _ (fixed_jet f).1,hv _ (fixed_jet f).2⟩
  obtain ⟨e,he⟩ := hh.of_jet
  exact ⟨e,he.symm⟩
theorem extract_size (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) :
    e.totalDegree ≤ f.totalDegree ∧ Bound H (extent f) (depth f) ![0,0] := by
  have hm : fromJet f ∈ boxSpace slots Ω (extent f) (depth f) ![0,0] := by
    rw [fromJet_mem];exact depth_mem f
  constructor
  · rw [←jet_width,←jet_width,←he]
    exact Finset.sup_mono l.small
  rw [bound_raw,boxSpace,mem_restrictSupport_iff]
  rw [boxSpace,mem_restrictSupport_iff] at hm
  exact fun _ hx => hm (l.small hx)
theorem extract_zero (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e)
    (hz : aeval (point g s z) (fromJet f) = 0) : aeval (jets g s z) e = 0 := by
  rw [←partials_eval,←he,raw_eval,l.zeros _ _ _ hz,map_zero]
theorem descent_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) (hq : ¬ f ∣ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) (ha : 75184 ≤ a) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := ¬visible e (jets g s z)
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  obtain ⟨hd,hc⟩ := extract_size l he
  have hn : e ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have hl₀ := missing_price hg hh (hU.trans hs) hn
    (hd.trans_lt (static_limit (hf.le.trans (by norm_num)))) (fun _ h => (mem_filter.mp h).2)
  have hl₀' : (U.card:ℚ) ≤ 548792*(f.totalDegree:ℚ)^2 := hl₀.trans (by gcongr)
  have hl₁ := visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
    (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h => by rw [←partials_eval];exact hz z (hW h))
    (fun z h => extract_zero l he (hz z (hW h))) (fun z h => not_not.mp (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
    (Or.inr ⟨hl₀',hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem scaled_support {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    (C u*f).support = f.support := by
  ext m
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact ⟨right_ne_zero_of_mul,fun h => mul_ne_zero hu h⟩
theorem scaled_area {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    staticFee slots (fromJet (C u * f)) = staticFee slots (fromJet f) := by
  rw [staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
  simp only [wt,scaled_support hu]
theorem static_W (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f)) (hv : 0 < degreeOf 2 f)
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  obtain ⟨H,l⟩ := choose_lift hp.ne_zero
  obtain ⟨e,he⟩ := extract_fixed l
  by_cases hq : f ∣ e
  case neg => exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
  obtain ⟨u,hu,hu'⟩ := l.proportional (by rw [he];exact map_dvd fromJet hq)
  have hq' : Prime (C u*f) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
  have he' : includeRaw H = fromJet (C u*f) := by rw [map_mul,fromJet,rename_C];exact hu'
  have hv' : 0 < degreeOf 2 (C u*f) := by
    rw [degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
  have hz' : ∀ z ∈ Γ,aeval (jets g s z) (C u*f) = 0 := by
    intro z h
    rw [map_mul,←partials_eval g s z f,hz z h,mul_zero]
  rw [←scaled_area hu]
  exact raw_price hD hs hw (by rwa [scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f))
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
  case inr => exact static_W hD hs hw hf hp hv hg hh hz
  have hq := jet_prime hp
  have hm : 1 ≤ f.totalDegree := by
    by_contra! ht
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
    have hn : f.coeff 0 ≠ 0 := fun h => hq.ne_zero (he.trans (by rw [h,map_zero]))
    exact hq.not_isUnit (by rw [he];exact (isUnit_iff_ne_zero.mpr hn).map C)
  have ha := plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
    (fun z h => by rw [←partials_eval];exact hz z h)
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have hx := trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
    (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
  rwa [add_zero] at hx
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
open Iris71.Certificate.Data
theorem static_choice (p : Agreement g s t h) (ht : 264940000000000000 = t.card)
    (hw : (h ≤ 1475 ∧ a = 76142) ∨ (h ≤ 1626 ∧ a = 76446) ∨ (h ≤ 5516 ∧ a = 84060)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd⟩ := p
  let m := if a = 76142 then 19048 else if a = 76446 then 19107 else 21051
  have hl : 19048 ≤ m := by unfold m;split_ifs <;> decide
  have hu : m ≤ 21051 := by unfold m;split_ifs <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94485+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split_ifs <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136587 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 19048 ∧ a = 76142) ∨ (m = 19107 ∧ a = 76446) ∨ (m = 21051 ∧ a = 84060)
  unfold m
  split_ifs <;> omega

theorem static_tuned (p : Agreement g s t h) (ht : 264940000000000000 = t.card) (hh : Span72 h)
    {F : R} (hp : Prime F) (hf : Fixed F) (hc : staticFee slots F < 11) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ trimRate 84060 * staticFee slots F^3 := by
  obtain ⟨D,hD,rfl,hw⟩ := static_choice (a:=84060) p ht (.inr (.inr ⟨hh.high,rfl⟩))
  obtain ⟨f,rfl⟩ := hf.of_jet
  exact static_jet hD hs hw hc hp p hh hz
end Iris71.Geo.Ruling.Tuned
end
end
end UnitRevisedStone

section UnitRevisedTotals
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}

theorem fixed_rate (x y : ℚ) (hx : 0 ≤ x) (hl : x < 110/10) (hy : 95/100 ≤ y) :
    trimRate 84060 * x^3 ≤ y * (1/20 * (444/100*x)) * Settlement.scale := by
  have h : 0 ≤ trimRate 84060 := by norm_num [trimRate,Dual.V]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
  have h₂ := mul_le_mul_of_nonneg_right hy hx
  norm_num [trimRate,Dual.V,Settlement.scale] at h₁ ⊢
  linarith only [h₁,h₂,hx]

theorem fixed_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (th : Bounded N (z*unitC C) G C) (hl : 0 < E) (hu : E ≤ 20)
    (sel : Assignment N C z g w Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ v ∈ Δ, cut v ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (y : ℚ) (hy : 95/100 ≤ y) :
    (Δ.card:ℚ)/Settlement.scale ≤ y * ∑ P ∈ A₀, divWeight E P := by
  have hx := stationary_sum hs he th
  rw [hs.total] at hx
  have hh₀ (P : Ideal R) (_ : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  have hy₀ : 0 ≤ y := by linarith
  have hb := fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  rw [seed_sum hs,mul_sum,mul_sum,sum_mul,← fiber_sum Δ cut hm]
  refine sum_le_sum fun P hP => ?_
  have hz := hh₀ P hP
  have hsmall := (single_le_sum hh₀ hP).trans_lt hx
  have hin : φ P ∈ P := by
    have h : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
    rwa [←hs.span P hP] at h
  have hon : On g w P (fiber Δ cut P) := by
    intro v hv F hF
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    rw [←he] at hF
    exact sel.onMark v (hs₀ h) hF
  have hfit := static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans_eq (by norm_num))
    (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv => hon v hv _ hin)
  refine (hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
    (by norm_num [Settlement.scale])

def loadFour (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ P ∈ (divisors Γ cut).image cut, divWeight E P

theorem divisor_total (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedTotals

section UnitRevisedMaps
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

def nodeDebit (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (a : Ideal R) :=
  firstProjection.payment E (value 170000)
    (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)

def posted (p : Projection) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else p.actual E (isAxis P) P

def reserveAt (E : ℚ) (P : Ideal R) :=
  586300000000 * posted firstProjection E P + 41700000000 * posted secondProjection E P

def adjustment (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (A : Ideal R) :=
  if rankKid A = 1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))

def chargedAt (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K)
    (cut : K → Ideal R) (P : Ideal R) :=
  reserveAt E P + ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A

def netSamples (n : ℕ) (debit : ℚ) :=
  max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)

theorem netSamples_le (n : ℕ) (debit : ℚ) : netSamples n debit ≤ (n:ℚ)/Settlement.scale := by
  have hs := Settlement.Frame.scale_pos
  exact max_le (by positivity)
    (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)

theorem netSamples_paid (n : ℕ) {debit : ℚ} (hd : 0 ≤ debit) :
    (n:ℚ) ≤ netSamples n debit * Settlement.scale + debit := by
  rw [← sub_le_iff_le_add,← div_le_iff₀ Settlement.Frame.scale_pos]
  unfold netSamples
  rw [max_eq_right hd]
  exact le_max_right ..

/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K) (cut : K → Ideal R)
    (pick : Ideal R → Family) (P : Ideal R) : Entry where
  family := if P = ⊥ then .base else pick P
  t := closeTime i N C P
  N := netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
  Q := ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  G := if P = ⊥ then 0 else multiplier (isAxis P) E * degreeG P
  H := if P = ⊥ then 0 else firstProjection.actual E (isAxis P) P
  J := if P = ⊥ then 0 else secondProjection.actual E (isAxis P) P

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem credit_total :
    (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).Q) =
      q.children.due firstProjection E := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  rw [← q.node_paid]
  exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedMaps

section UnitRevisedEnrol
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem register (gap : i.gap ≤ j.gap) :
    Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
  time := by
    intro P _
    change value 215000 ≤ closeTime i N C P
    unfold closeTime
    split
    · exact (show value 215000 ≤ value 900000 by norm_num [value,rat]).trans q.time.le
    exact le_max_left _ _
  stop := by
    intro P hp
    by_cases hn : P = ⊥
    · change closeTime i N C P ≤ _
      rw [closeTime,ite_eq_left hn]
    exact (q.sponsor hp hn).2.2
  samples := by
    intro P _
    exact le_max_left ..
  idle := by
    intro P _ he
    simp only [registerRow,ite_eq_left he,and_self]
  parent := fun P hp hn => (q.sponsor hp hn).1
  start := by
    intro P hp hn
    obtain ⟨ht,ho⟩ := (q.sponsor hp hn).2.1
    exact ⟨ht,fun A ha hP hd => (add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
  jet := fun _ _ hn => if_neg hn
  first := fun _ _ hn => if_neg hn
  second := fun _ _ hn => if_neg hn

end Regular
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedEnrol

section UnitRevisedRetain
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

open Auction
variable {τ : ℚ} {M G k f : ℕ} {L : Layers (value M)} {J P : Ideal R}
variable {a : Certificate.Interval.Terms E}

theorem sheet_charge (hp : Surface J) (he : 0 < E) (hm : E ≤ 20)
    (ht : value 900000 < τ) :
    surfaceLoss J ≤ 50000000000 * secondProjection.payment E (value 170000)
      (τ-value 215000) J 1 := by
  change surfaceN J + 800000*surfaceJ J ≤ 50000000000 * ((τ-value 215000)*
    ((surfaceJ J+Settlement.A*surfaceN J)/(4*Settlement.A*Dual.V*E)))
  have hv : 0 < Settlement.A := by norm_num [Settlement.A]
  have hw := Dual.V_pos
  have h₂ := surfaceN_nn hp.size.le
  have h₃ := surfaceJ_nn hp.size.le
  have hz : 685/100000 ≤ τ-value 215000 := by norm_num [value,rat] at ht ⊢; linarith
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*Settlement.A*Dual.V by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
    (add_nonneg h₃ (mul_nonneg hv.le h₂))) (by norm_num))
  norm_num [Settlement.A,Dual.V]
  linarith only [h₂,h₃]

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

theorem heights (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1460 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1460 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem charge_nn (he : 0 < E) (P : Ideal R) (hP : P ∈ sponsors N C i Δ cut) : 0 ≤ chargedAt N C i E Δ cut P := by
  have hadj (A) (hA : A ∈ kids Δ cut) : 0 ≤ adjustment N C i A := by
    obtain ⟨hp,h₁,h₂,hc⟩ := q.kid hA
    have ht := (seated N C i A).low q.time hp h₂
    unfold adjustment
    split
    · exact surfaceLoss_nn h₂
    next hf =>
      have hd : dim A ≤ 1 := by unfold rankKid at hf; omega
      have hu : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        unfold timeL lastAt
        norm_num [value,rat] at ht
        linarith only [ht]
      have hR : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd
      have hN := lineN_nn hd
      have hH := lineH_nn hd
      unfold lineError
      positivity
  have hpost (p : Projection) : 0 ≤ posted p E P := by
    unfold posted
    split
    · exact le_rfl
    next hn => exact p.actual_nn he (q.sponsor hP hn).1
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpost _))
    (mul_nonneg (by norm_num) (hpost _))) (sum_nonneg fun _ h => hadj _ (mem_filter.mp h).1)

theorem child_adjustments (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2025000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx := (max_lt_iff.mp (q.children.both s)).2.le.trans (h.prices s.located.row)
  have he := s.survey.scale.large
  have ht (A) (ha : A ∈ R) := (seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
  unfold lineBill curvePart
  rw [sum_filter]
  apply le_trans _ (add_le_add
    (show 50000000000 * q.children.due secondProjection E ≤ 2025000000000 by linarith only [hx]) le_rfl)
  unfold Children.due
  rw [mul_sum]
  change (∑ A ∈ R, adjustment N C i A) ≤
    (∑ A ∈ R, 50000000000 * secondProjection.payment E (value 170000)
      (closeTime i N C (seating N C i A)-value 215000) A (rankKid A)) + _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have hc := (q.kid ha).2.2.2
  unfold adjustment
  by_cases hf : rankKid A = 1
  · rw [if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
    exact sheet_charge ((hc.resolve_left (fun z => by have := z.1; omega)).2) he hm (ht A ha)
  rw [if_neg hf,if_pos hf]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))

theorem sum_charged (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.child_adjustments s h hm]

theorem net_total (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedRetain

section UnitRevisedStore
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Auction
variable {i j : Bin} {k f : ℕ} {L : Layers (value M)}
theorem quoted_at (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) : Quoted k i := by
  interval_cases k
  · exact Auction.approved0 i hi
  · exact Auction.approved1 i hi
  · exact Auction.approved2 i hi
  · exact Auction.approved3 i hi
  · exact Auction.approved4 i hi

theorem Regular.quotes (q : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (pick : Ideal R → Dual.Family)
    (p : QuotePanel) (hv : Verified p) (hi : p.sheet.law.hi = i.hi)
    (hf : p.sheet.rate = fees k i)
    (hs : ∀ P ∈ sponsors N C i Δ cut, p.Classified (registerRow N C i E Δ cut pick P)) :
    ∀ P ∈ sponsors N C i Δ cut, ∃ x : Quote,
      x.Applies (registerRow N C i E Δ cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i) := by
  let row := registerRow N C i E Δ cut pick
  have positive (P) (hp : P ∈ sponsors N C i Δ cut) : 0 ≤ (row P).Q := by
    obtain ⟨x,hx,_⟩ := hv.covered (hs P hp)
    exact le_trans (mul_nonneg (Dual.val_nn _) hx.nonneg) hx.child
  intro P hp
  obtain ⟨x,hx,hc⟩ := hv.covered (hs P hp)
  unfold Auction.Sheet.earned at hc
  rw [hi,hf] at hc
  refine ⟨x.quote i.hi,hx.applies ?_,of_decide_eq_true hc⟩
  have hh : (row P).Q ≤ ∑ a ∈ sponsors N C i Δ cut, (row a).Q := single_le_sum positive hp
  exact hh.trans ((q.credit_total _ pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedStore
