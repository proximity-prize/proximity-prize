-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactPrimitive
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

section
variable {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
  {F : A} {ψ : A →+* D} {a b : D}

def comes (ψ : A →+* D) (F : A) (a : D) : Prop :=
  ∃ u v : A, ¬F ∣ v ∧ IsUnit (ψ v) ∧ ψ u = ψ v * a

theorem comes.self (hF : Prime F) (ψ : A →+* D) (u : A) : comes ψ F (ψ u) :=
  ⟨u,1,hF.not_dvd_one,by simp,by simp⟩

theorem comes.add (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a+b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*v'+u'*v,v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_add,map_mul,map_mul,map_mul,he,he']
  ring

theorem comes.mul (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a*b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*u',v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_mul,map_mul,he,he']
  ring

theorem comes.poly {R : Type} [CommRing R]
    (hF : Prime F) (ρ : R[X] →+* D)
    (hc : ∀ r, comes ψ F (ρ (C r))) (hx : comes ψ F (ρ X)) (p : R[X]) :
    comes ψ F (ρ p) := by
  induction p using Polynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add];exact comes.add hF hp hq
  | monomial n c ih => rw [pow_succ,←mul_assoc,map_mul]; exact comes.mul hF ih hx

theorem comes.of_dvd {u v : A} (h : F ∣ u) (hv : IsUnit (ψ v)) (he : ψ u = ψ v * a) :
    ψ F ∣ a := by
  have h' : ψ F ∣ ψ v * a := he ▸ _root_.map_dvd ψ h
  exact (IsUnit.dvd_mul_left hv).mp h'

theorem map_mem (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d)
    {u : A} (h : ψ F ∣ ψ u) : F ∣ u := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,v,hv,_,hc⟩ := hall d
  have he : v*u=F*c := by
    apply hψ
    rw [map_mul,map_mul,hd,hc]
    ring
  exact (hF.dvd_or_dvd (show F ∣ v*u from ⟨_,he⟩)).resolve_left hv

theorem map_prime (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d) :
    Prime (ψ F) := by
  refine ⟨fun h => hF.ne_zero (hψ (h.trans (map_zero ψ).symm)),?_,?_⟩
  · intro h
    exact hF.not_dvd_one (map_mem hF hψ hall (by rw [map_one]; exact h.dvd))
  intro a b hab
  obtain ⟨u,v,_,hv,ha⟩ := hall a
  obtain ⟨u',v',_,hv',hb⟩ := hall b
  have h : ψ F ∣ ψ (u*u') := by
    rw [map_mul,ha,hb,mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right hab _
  exact (hF.dvd_or_dvd (map_mem hF hψ hall h)).imp
    (fun hu => comes.of_dvd hu hv ha) (fun hu => comes.of_dvd hu hv' hb)

end

abbrev Seeds (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Param (K : Type) [Field K] := FractionRing (Seeds K)
abbrev Tris (D : Type) [CommRing D] := D[X][X][X]
abbrev Bis (D : Type) [CommRing D] := D[X][X]

variable {K : Type} [Field K] {D : Type} [CommRing D]

def put (D : Type) [CommRing D] : D →+* Tris D :=
  C.comp (C.comp C)

def place (ι : Seeds K →+* D) : Global K →+* Tris D :=
  MvPolynomial.eval₂Hom ((put D).comp (ι.comp MvPolynomial.C))
    ![C (C X), C X, X, put D (ι (MvPolynomial.X 0)), put D (ι (MvPolynomial.X 1))]

def seedMap (K : Type) [Field K] : Seeds K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 3,MvPolynomial.X 4]

def back (K : Type) [Field K] : Tris (Seeds K) →+* Global K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (seedMap K) (MvPolynomial.X 0))
      (MvPolynomial.X 1)) (MvPolynomial.X 2)

theorem place_seed (ι : Seeds K →+* D) (f : Seeds K) :
    place ι (seedMap K f) = put D (ι f) := by
  have hh : (place ι).comp (seedMap K) = (put D).comp ι := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [seedMap,place]
    intro i
    fin_cases i <;> simp [seedMap,place]
  exact DFunLike.congr_fun hh f

theorem back_place (K : Type) [Field K] :
    Function.LeftInverse (back K) (place (RingHom.id (Seeds K))) := by
  have hh : (back K).comp (place (RingHom.id (Seeds K))) = RingHom.id (Global K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [place,put,back,seedMap]
    intro i
    fin_cases i <;> simp [place,put,back,seedMap]
  exact fun f => DFunLike.congr_fun hh f

def extend (ι : Seeds K →+* D) : Tris (Seeds K) →+* Tris D :=
  mapRingHom (mapRingHom (mapRingHom ι))

theorem extend_place (ι : Seeds K →+* D) :
    place ι = (extend ι).comp (place (RingHom.id (Seeds K))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [place,put,extend]
  intro i
  fin_cases i <;> simp [place,put,extend]

theorem place_injective (ι : Seeds K →+* D) (hι : Function.Injective ι) :
    Function.Injective (place ι) := by
  rw [extend_place]
  have h₁ : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hι
  have h₂ : Function.Injective (mapRingHom (mapRingHom ι)) := Polynomial.map_injective _ h₁
  have h₃ : Function.Injective (extend ι) := Polynomial.map_injective _ h₂
  exact h₃.comp (back_place K).injective

abbrev ι (K : Type) [Field K] := algebraMap (Seeds K) (Param K)
abbrev rationalize (K : Type) [Field K] := place (ι K)

theorem convert_inj (K : Type) [Field K] : Function.Injective (rationalize K) :=
  place_injective _ (IsFractionRing.injective ..)

theorem all_fractions {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (r : Param K) :
    comes (rationalize K) F (put (Param K) r) := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (Seeds K) r
  have hn : ι K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hu : IsUnit (rationalize K (seedMap K y)) := by
    rw [rationalize,place_seed]
    exact hn.isUnit.map _
  refine ⟨seedMap K x,seedMap K y,?_,hu,?_⟩
  · intro hd
    have h := natDegree_le_of_dvd (_root_.map_dvd (rationalize K) hd) hu.ne_zero
    rw [hz] at h
    simp [rationalize,place_seed,put] at h
  have hx : ι K x = ι K y * r := by
    rw [←he,mul_div_cancel₀ _ hn]
  rw [rationalize,place_seed,place_seed,←map_mul,hx]

theorem all_three {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    {ψ : A →+* Tris D} {F : A} (hF : Prime F)
    (h₀ : ∀ r : D, comes (D:=Tris D) ψ F (put D r))
    (hx : comes (D:=Tris D) ψ F (C (C (X:D[X])))) (hy : comes (D:=Tris D) ψ F (C (X:Bis D))) (hz : comes (D:=Tris D) ψ F (X:Tris D))
    (p : Tris D) : comes (D:=Tris D) ψ F p := by
  have h₁ (f : D[X]) : comes (D:=Tris D) ψ F (C (C f)) := by
    refine comes.poly (D:=Tris D) (R:=D) (ψ:=ψ) hF (C.comp C) ?_ hx f
    intro r
    exact h₀ r
  have h₂ (g : Bis D) : comes (D:=Tris D) ψ F (C g) := by
    exact comes.poly (D:=Tris D) (R:=D[X]) (ψ:=ψ) hF C h₁ hy g
  exact comes.poly (D:=Tris D) (R:=Bis D) (ψ:=ψ) hF (RingHom.id _) h₂ hz p

theorem all_polynomials {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (p : Tris (Param K)) :
    comes (rationalize K) F p := by
  refine all_three (D:=Param K) (ψ:=rationalize K) hF (all_fractions hF hz) ?_ ?_ ?_ p
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 0)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 1)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 2)

theorem rational_prime {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) :
    Prime (rationalize K F) :=
  map_prime hF (convert_inj K) (all_polynomials hF hz)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

variable {K : Type} [Field K] {F : Global K}
def biseed (K : Type) [Field K] : K →+* Bis (Param K) :=
  (C.comp C).comp ((ι K).comp MvPolynomial.C)

def T (K : Type) [Field K] : Fin 5 → Bis (Param K) :=
  ![C X,X,0,C (C (ι K (MvPolynomial.X 0))),C (C (ι K (MvPolynomial.X 1)))]

def bi (K : Type) [Field K] : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (T K)

def erase (K : Type) [Field K] : Global K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j=2 then MvPolynomial.C 0 else MvPolynomial.X j)

theorem erase_spec (F : Global K) :
    rationalize K (erase K F) = C (bi K F) := by
  have he : (rationalize K).comp (erase K) = C.comp (bi K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rationalize,place,put,erase,biseed,bi]
    intro i
    fin_cases i <;> simp [rationalize,place,put,erase,T,bi]
  exact DFunLike.congr_fun he F

theorem erase_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    erase K F = F := by
  refine MvPolynomial.hom_congr_vars (f₁:=erase K) (f₂:=RingHom.id (Global K)) ?_ ?_ (rfl : F=F)
  · ext a
    simp [erase]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  simp [erase,h]

theorem convert_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    rationalize K F = C (bi K F) := by
  rw [←erase_spec,erase_free hz]

theorem bi_ne (hz : MvPolynomial.degreeOf 2 F = 0) (hn : F ≠ 0) : bi K F ≠ 0 := by
  intro he
  apply hn
  apply convert_inj K
  rw [convert_free hz,he,map_zero,map_zero]

theorem layer_zero (F : Global K) (r : ℕ) :
    MvPolynomial.degreeOf 2 (layer r F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro i hi
  obtain ⟨j,hj,h₂,rfl⟩ := layer_support hi
  simp [Finsupp.tsub_apply,h₂]

theorem convert_layer (hz : MvPolynomial.degreeOf 2 F=1) :
    rationalize K F = C (bi K (layer 1 F))*X+C (bi K (layer 0 F)) := by
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (rationalize K) he
  rw [map_add,map_mul,convert_free (layer_zero ..),convert_free (layer_zero ..)] at he'
  have hx : rationalize K (MvPolynomial.X 2) = X := by simp [rationalize,place]
  rw [he',hx]
  exact congrArg (fun t : Tris (Param K) => t + C (bi K (layer 0 F)))
    (mul_comm (X:Tris (Param K)) (C (bi K (layer 1 F))))

theorem linear_relprime {D : Type} [CommRing D] [IsDomain D] (P Q : D) (hQ : Q ≠ 0)
    (hF : Prime (C Q*X+C P)) : IsRelPrime P Q := by
  intro r hp hq
  have hd : C r ∣ C Q*X+C P :=
    dvd_add (dvd_mul_of_dvd_left (map_dvd C hq) _) (map_dvd C hp)
  obtain ⟨t,ht⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit ht with hu|hu
  · simpa using hu.map (Polynomial.evalRingHom 0)
  have hdiv : C Q*X+C P ∣ C r := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨u,by rw [ht,mul_assoc,hu,mul_one]⟩
  have hr : r ≠ 0 := ne_zero_of_dvd_ne_zero hQ hq
  have h := natDegree_le_of_dvd hdiv (C_ne_zero.mpr hr)
  rw [natDegree_linear hQ,natDegree_C] at h
  omega

theorem relation (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) :
    bi K (layer 1 F) ≠ 0 ∧ IsRelPrime (bi K (layer 0 F)) (bi K (layer 1 F)) := by
  have hQ : layer 1 F ≠ 0 := by
    intro h
    have he := layer_eq hz
    rw [h,mul_zero,sub_neg_eq_add,zero_add] at he
    have h₀ := layer_zero F 0
    rw [←he,hz] at h₀
    omega
  have h₁ := bi_ne (layer_zero ..) hQ
  refine ⟨h₁,linear_relprime _ _ h₁ ?_⟩
  rw [←convert_layer hz]
  exact rational_prime hF (by rw [convert_layer hz,natDegree_linear h₁])

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r : ℕ}

def weighted {D : Type} [Field D] (P : Bis D) (k H : ℕ) :=
  ∀ j : ℕ, P.coeff j ≠ 0 → (P.coeff j).natDegree+j*k ≤ H

theorem weighted_sum {D I : Type} [Field D] (s : Finset I) (g : I → Bis D)
    (hg : ∀ i ∈ s, weighted (g i) k H) : weighted (∑ i ∈ s, g i) k H := by
  intro j hj
  rw [finsetSum_coeff] at hj ⊢
  obtain ⟨i,hi,hni⟩ := exists_ne_zero_of_sum_ne_zero hj
  have ha : j*k ≤ H := (Nat.le_add_left ..).trans (hg i hi j hni)
  rw [←Nat.le_sub_iff_add_le ha]
  apply natDegree_sum_le_of_forall_le
  intro l hl
  by_cases hn : (g l).coeff j = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_sub_iff_add_le ha).mpr (hg l hl j hn)

def tag (u : K) (i : Exp) : Param K :=
  ι K (MvPolynomial.C u) * ι K (MvPolynomial.X 0) ^ i 3 * ι K (MvPolynomial.X 1) ^ i 4

theorem bi_monomial (u : K) (i : Exp) (hi : i 2=0) :
    bi K (MvPolynomial.monomial i u) = C (C (tag u i)*X^(i 0))*X^(i 1) := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (MvPolynomial.X k : Global K)^i k) =
      MvPolynomial.X 0^(i 0)*(MvPolynomial.X 1^(i 1)*(MvPolynomial.X 2^(i 2)*
       (MvPolynomial.X 3^(i 3)*(MvPolynomial.X 4^(i 4)*1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [bi,biseed,T,tag,hi,pow_zero,_root_.map_mul,_root_.map_pow,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
  simp
  <;> ring

theorem bi_weight (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 0+i 1*k ≤ H) : weighted (bi K F) k H := by
  conv => arg 1; rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply weighted_sum
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  intro j hj
  rw [coeff_C_mul_X_pow] at hj ⊢
  split_ifs at hj ⊢ with he
  · subst j
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      ((Nat.add_le_add_right (natDegree_X_pow _).le _).trans (h i hi))
  exact (hj rfl).elim

theorem bi_depth (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 1 ≤ q) : (bi K F).natDegree ≤ q := by
  rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (h i hi))

theorem layer_degrees (F : Global K) (r k : ℕ) :
    (bi K (layer r F)).natDegree ≤ F.support.sup jet - r ∧
    weighted (bi K (layer r F)) k (altitude k F-(k-1)*r) := by
  constructor
  · apply bi_depth (layer_zero ..)
    intro i hi
    obtain ⟨j,hj,he,rfl⟩ := layer_support hi
    have hv := Finset.le_sup (f:=jet) hj
    change j 1+j 2 ≤ F.support.sup jet at hv
    simp [Finsupp.tsub_apply,Finsupp.single_apply]
    <;> omega
  apply bi_weight (layer_zero ..)
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have hv := Finset.le_sup (f:=load k) hj
  change load k j ≤ altitude k F at hv
  unfold load at hv
  rw [he,mul_comm k (j 1)] at hv
  simp [Finsupp.tsub_apply,Finsupp.single_apply]
  <;> omega


theorem quintic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 5)
    (hx : altitude k F = 5*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 0 F)) k (5*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 4 ∧ weighted (bi K (layer 1 F)) k (4*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

theorem sextic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 6)
    (hx : altitude k F = 6*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 6 ∧ weighted (bi K (layer 0 F)) k (6*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 1 F)) k (5*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r s : ℕ}

def includeK (K : Type) [Field K] := (ι K).comp MvPolynomial.C

def project (v : Bis (Param K)) : Space K →+* Bis (Param K) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (biseed K) ![X,v,T K 3,T K 4]) (C X)

@[simp] theorem project_X (v : Bis (Param K)) : project v Polynomial.X = C X := by
  simp [project]

@[simp] theorem project_C (v : Bis (Param K)) (a : K) :
    project v (C (MvPolynomial.C a)) = biseed K a := by simp [project]

@[simp] theorem project_var (v : Bis (Param K)) (i : Fin 4) :
    project v (C (var K i)) = (![X,v,T K 3,T K 4] : Fin 4 → Bis (Param K)) i := by
  simp [project,var]

theorem project_smul (v : Bis (Param K)) (a : K) (G : Space K) :
    project v (a • G) = biseed K a * project v G := by
  rw [Algebra.smul_def,_root_.map_mul]
  have ha : algebraMap K (Space K) a = C (MvPolynomial.C a) := rfl
  rw [ha,project_C]

def ordinaryCenter (α b : K) : Center K :=
  ⟨X + C (MvPolynomial.C α), C (MvPolynomial.C b),1,0⟩

def fiberValues (α b : K) (v : Bis (Param K)) : Fin 5 → Bis (Param K) :=
  ![C X+biseed K α,biseed K b+C X*X,X+C X*v,T K 3,T K 4]

def fiber (α b : K) (v : Bis (Param K)) : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (fiberValues α b v)

theorem project_pull (α b : K) (v : Bis (Param K)) (H : ℕ) (F : Global K) :
    project v ((ordinaryCenter α b).pull 1 H F) = fiber α b v F := by
  change _ = MvPolynomial.eval₂ (biseed K) (fiberValues α b v) F
  rw [Center.pull_apply,_root_.map_sum,MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro i hi
  rw [project_smul,Center.column]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
  simp [Center.first,Center.second,ordinaryCenter,seed,y,z,fiberValues]
  <;> ring_nf <;> simp

def shift (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (taylorAlgHom (C (includeK K b))).toRingHom.comp
    (Polynomial.mapRingHom (taylorAlgHom (includeK K α)).toRingHom)

def dilate (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (compRingHom (C X*X)).comp (shift α b)

theorem dilate_apply (α b : K) (P : Bis (Param K)) :
    dilate α b P = (shift α b P).comp (C X*X) := rfl

theorem fiber_free (α b : K) (v : Bis (Param K)) (hz : MvPolynomial.degreeOf 2 F = 0) :
    fiber α b v F = dilate α b (bi K F) := by
  refine MvPolynomial.hom_congr_vars (f₁:=fiber α b v)
    (f₂:=(dilate α b).comp (bi K)) ?_ ?_ (rfl : F=F)
  · apply RingHom.ext
    intro c
    simp [fiber,bi,biseed,dilate_apply,shift]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  fin_cases i <;> simp [fiber,bi,h,fiberValues,T,dilate_apply,shift,biseed,includeK,add_comm] at *

theorem local_divides {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) (v : Bis (Param K)) :
    (C X)^s ∣ dilate α b (bi K (layer 0 F)) + (X+C X*v)*dilate α b (bi K (layer 1 F)) := by
  have hh := _root_.map_dvd (project v) hd
  rw [_root_.map_pow,project_X,project_pull] at hh
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (fiber α b v) he
  rw [_root_.map_add,_root_.map_mul,fiber_free α b v (layer_zero ..),fiber_free α b v (layer_zero ..)] at he'
  have hx : fiber α b v (MvPolynomial.X 2) = X+C X*v := by simp [fiber,fiberValues]
  rw [hx,add_comm] at he'
  rw [he'] at hh
  exact hh

theorem ordinary_rows {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) :
    (C X)^s ∣ (shift α b (bi K (layer 0 F))).comp (C X*X) +
      X*(shift α b (bi K (layer 1 F))).comp (C X*X) ∧
    (C X)^s ∣ C X * (shift α b (bi K (layer 1 F))).comp (C X*X) := by
  have h₀ := local_divides hz hd 0
  have h₁ := local_divides hz hd 1
  rw [mul_zero,add_zero] at h₀
  rw [mul_one,add_mul,←add_assoc] at h₁
  have h := dvd_sub h₁ h₀
  rw [add_sub_cancel_left] at h
  exact ⟨h₀,h⟩

theorem pole_divides {β : K} (hz : MvPolynomial.degreeOf 2 F=1)
    (hd : MvPolynomial.X 0 - MvPolynomial.C β ∣ F - erase K F) :
    C (X - C (includeK K β)) ∣ bi K (layer 1 F) := by
  have hx : rationalize K (MvPolynomial.X 0 - MvPolynomial.C β) =
      C (C (X - C (includeK K β))) := by
    rw [_root_.map_sub]
    simp [rationalize,place,put,includeK]
  have hh := _root_.map_dvd (rationalize K) hd
  rw [hx,_root_.map_sub (rationalize K),convert_layer hz,erase_spec,C_dvd_iff_dvd_coeff] at hh
  simpa [coeff_sub,coeff_add,coeff_C_mul_X,coeff_C] using hh 1

end Koala29.Contact.Rational
end
