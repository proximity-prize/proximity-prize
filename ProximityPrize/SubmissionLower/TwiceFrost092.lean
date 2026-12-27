-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceFrost091
import ProximityPrize.SubmissionLower.Arc006
import ProximityPrize.SubmissionLower.TwiceSky049
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPass71 -/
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
open _root_.Dew71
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
open _root_.Dew71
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
    (hg : Tariff B B.a B.b G s) (hx : G ∉ Ideal.span {R}) (hs : s ≤ 1757705624)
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
  have h₆ := mul_le_mul (by exact_mod_cast hs : (s:ℚ) ≤ 1757705624) q.area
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
def width (f : Family) : Rate := ⟨2*f.gap⟩
def precision : ℕ := 1100000
def Window (f : Family) (a : ℕ) :=
  (f.gap = 19002 ∧ a = 76030) ∨ (f.gap = 20962 ∧ a = 83868)
theorem Window.allow (q : Window f a) : 75184 ≤ a := by rcases q with h|h <;> omega
theorem width_order (b : f.Basis) : b.d < (width f).x := by
  have := b.range
  have := f.low
  simp only [width]
  omega
theorem Window.slack (q : Window f a) (b : f.Basis) :
    (width f).wt b.d + 330000 ≤ a*((width f).x-f.gap) := by
  rcases q with ⟨h,rfl⟩|⟨h,rfl⟩ <;> simp only [Rate.wt,width,h] <;> omega
theorem width_max (b : f.Basis) : (width f).wt b.d ≤ 1757705624 := by
  have hx : (width f).x ≤ 41924 := by have := f.high; simp only [width];omega
  have hh := Nat.mul_le_mul hx hx
  unfold Rate.wt
  omega
theorem width_valid (b : f.Basis) : (width f).Valid b.d := by
  have hx : (width f).x ≤ 41924 := by have := f.high; simp only [width];omega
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
    (h : Trial B d R v P T j a) (w : Window f a) (b : f.Basis)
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
    (w : Window f a) (b : f.Basis)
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
theorem RegularPacket.curve_cap (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : Window f a) (b : f.Basis)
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
    (w : Window f a) (b : f.Basis) :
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
    (w : Window f a) (b : f.Basis) :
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
open _root_.Twice.Atlas71 Atlas71.Multi
open _root_.Twice.Atlas71.Physical (threeSlots)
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
open _root_.Twice.Atlas71 Atlas71.Multi
open _root_.Twice.Atlas71.Physical (threeSlots)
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
open _root_.Twice.Atlas71 Atlas71.Multi
open _root_.Twice.Atlas71.Physical (threeSlots)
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
open _root_.Twice.Atlas71 Atlas71.Multi
open _root_.Twice.Atlas71.Physical (threeSlots)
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
open Iris71 Iris71.Geo Iris71.Dual
theorem RegularPacket.bill {f : _root_.Dew71.Family} (p : RegularPacket k f j ι d R T) (w : Window f a)
    (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40) (hw : WeightCap Fin.val v R)
    (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204) (hl : v ≤ 2*R.totalDegree)
    (hi : Iris71.Link.jet θ R.totalDegree v ≤ c) :
    (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(4*c^3/V^2) := by
  obtain ⟨b⟩ := _root_.Dew71.Family.basis f
  have hh := p.count (double_duty hp hv hc hw ht hm hl) w b
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := Ruling.stage_arithmetic ⟨by positivity,by exact_mod_cast hl⟩ hi
  rw [show (16:ℚ)*c^3/V^2 = 4*(4*c^3/V^2) by ring] at h
  linarith only [full_area hp hv hw,h]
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
open _root_.Dew71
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
end Twice
