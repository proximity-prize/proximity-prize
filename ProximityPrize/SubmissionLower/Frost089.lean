-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Frost088
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewStaticPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
structure FixedPair (δ : Derivation ℤ H H) (b : f.Basis) (A B : Polynomial H) (y : ℕ) : Prop where
  neA : A ≠ 0
  neB : B ≠ 0
  coprime : IsCoprime A B
  capA : A.natDegree ≤ y+b.d
  capB : B.natDegree+b.d ≤ y
  full : A.natDegree = y+b.d ∨ B.natDegree+b.d = y
  left : coeffDer δ A = 0
  right : coeffDer δ B = 0
theorem Reconstruction.mapped_pair (h : Reconstruction φ b ι u M d n s)
    (hd : NaturalDeriv F δ) :
    FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size := by
  let ρ : Polynomial F →+* Polynomial H := mapRingHom (lifted H)
  have ha : (h.A.map (lifted H)).natDegree = h.pair.A.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
  have hb : (h.B.map (lifted H)).natDegree = h.pair.B.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
  exact ⟨(Polynomial.map_ne_zero h.neA), (Polynomial.map_ne_zero h.neB),
    h.coprime.map ρ,ha.trans_le h.pair.capA,by rw [hb];exact h.pair.capB,
    by rw [ha,hb];exact h.pair.full,
    coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem FixedPair.candidate (h : FixedPair δ b A B y)
    (r : Orbit ψ M d δ)
    (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i,nodeAt ι u i ≠ 0)
    (hm : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a)
    (hn : 0 < n)
    (he : eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
      ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)) :
    ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B := by
  let T := taylorAlgHom (baseMap ψ u)
  have hd : δ (baseMap ψ u) = 1 := by
    have h' : δ (baseMap ψ u) = baseMap ψ (d u) := r.base _
    rw [h',hu,map_one]
  have hi : Function.Injective T := (taylorEquiv _).injective
  have hT (P : Polynomial H) : (T P).natDegree = P.natDegree := natDegree_taylor ..
  refine ⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
    h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
    by rw [hT];exact h.capB,by rw [hT,hT];exact h.full,?_⟩,rfl,rfl⟩
  have horizontal (P : Polynomial H) (hP : coeffDer δ P = 0) :
      Horizontal δ (n-1) (T P) := by
    apply Horizontal.of_zero
    change sweep δ (taylor _ P) = 0
    rw [translate_sweep hd,hP,map_zero]
  have hh := ((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
    ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
  have hl : ∀ i < n-1,(i+1:H) ≠ 0 := by
    intro i hi
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
  have h₀ := b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) r.denom (by rw [Motion.flow];exact hm) hn
  have hc' := hh.extend_order
  rw [Nat.sub_add_cancel hn] at hc'
  refine hc' ?_ hl
  unfold row
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
  have ht (P : Polynomial H) : eval 0 (T P) = eval (baseMap ψ u) P := by
    change eval _ (taylor _ _) = _
    rw [taylor_eval,zero_add]
  have hP : eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.P
  have hQ : eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.Q
  have hR : eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.R
  have hS : eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.S
  simp only [ht,Motion.flow,hP,hQ,hR,hS]
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
  linear_combination he
end Dew71
end
end

/- AtlasDewContinued71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
structure Continued (ψ : MvPolynomial Coord E →+* H) (b : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (A B : Polynomial H) (y n : ℕ) : Prop where
  denom : ψ M.D ≠ 0
  moving : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a
  fresh : ∀ i,nodeAt ι u i ≠ 0
  pair : ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B
theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(65000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end Dew71
end
end

/- AtlasDewContinueCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
theorem Primitive.singular {V W : Polynomial H} (p : Primitive V W t y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    (square V W (s+t) (s-t)).det = 0 := by
  have hb := p.capB
  let v := Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
  have ha : leftPoly v = p.A :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
  have hh : rightPoly v = p.B :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : p.B.natDegree < s-t)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
  · intro hv
    rw [hv] at ha
    exact p.nonzeroA (by simpa [leftPoly] using ha.symm)
  rw [square_kernel,ha,hh]
  exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact
theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end Dew71
end
end

/- AtlasDewTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
theorem base_is (θ : MvPolynomial Coord E →ₐ[E] H) :
    baseMap θ.toRingHom = algebraMap E H := RingHom.ext fun x => θ.commutes x
theorem Fresh.const_map (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) :
    (algebraMap E H).comp ι = (lifted H).comp ((baseMap φ).comp ι) := by
  subst ι
  ext a
  change algebraMap E H (ν (C (κ₀ a))) = lifted H (baseMap φ (lifted E (κ₀ a)))
  rw [hc,h,map_C];rfl
theorem Fresh.mix (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R S : Polynomial K) (A B : Polynomial F) :
    eval (algebraMap E H (ν Polynomial.X))
      (R.map ((algebraMap E H).comp ι) * A.map (lifted H) +
       S.map ((algebraMap E H).comp ι) * B.map (lifted H)) =
      κ (R.map (ρ.comp ι)*A + S.map (ρ.comp ι)*B) := by
  rw [h,map_X,hi]
  conv_rhs => rw [←fresh_eval]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem Reconstruction.fresh_value
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
    θ.toRingHom (MvPolynomial.X M.value) *
      eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) := by
  rw [base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
  exact (div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem Reconstruction.continued
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0) (hn : 0 < n)
    (hchar : ∀ i,i+1 < n → (i+1:E) ≠ 0)
    (hor : Orbit θ.toRingHom M d δ)
    (hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n := by
  have hm (a : E) : θ.toRingHom (MvPolynomial.X M.value) ≠ baseMap θ.toRingHom a := by
    intro hh
    apply g.moving a
    have hr : MvPolynomial.X M.value-MvPolynomial.C a ∈ RingHom.ker θ.toRingHom := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr hh
    have hh' := RingHom.mem_ker.mp (hker hr)
    rw [map_sub] at hh'
    exact sub_eq_zero.mp hh'
  have hQ : κ g.den ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hn (by rw [h',eval_zero])
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,he.constant]
  exact ⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
    (g.fresh_value h hc hi hQ hθ)⟩
end Dew71
end
end

/- AtlasDewStretch71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem scalar (a : E) : lifted H (algebraMap E F a) = λ₀ (ν (C a)) := by
  rw [h,map_C]
  rfl
include h in
theorem span (s : Set F) :
    stretch L H (Submodule.span E s) = Submodule.span L (lifted H '' s) := by
  apply le_antisymm
  · rw [stretch,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ Submodule.span E s at hx
    change lifted H x ∈ Submodule.span L (lifted H '' s)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y,hy,rfl⟩
    | zero => rw [map_zero];exact zero_mem _
    | add _ _ _ _ hu hv => rw [map_add];exact add_mem hu hv
    | smul r y _ hy =>
      rw [Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))
include h in
theorem power (s : Set F) (n : ℕ) :
    stretch L H ((Submodule.span E s)^n) = (Submodule.span L (lifted H '' s))^n := by
  rw [Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis [FiniteDimensional E V] :
    ∃ v : Fin (finrank E V) → F, LinearIndependent E v ∧
      Submodule.span E (Set.range v) = V := by
  let b := Module.finBasis E V
  refine ⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank [FiniteDimensional E V] :
    finrank L (stretch L H V) = finrank E V := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  conv_lhs => rw [←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite [FiniteDimensional E V] : FiniteDimensional L (stretch L H V) := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  rw [←he,h.span]
  exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end Fresh
end Dew71
end
end

/- AtlasDewFreshClear71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem clear [Finite I] [FiniteDimensional E V] {v : I → H}
    (hv : ∀ i,v i ∈ stretch L H V) :
    ∃ d : L, d ≠ 0 ∧ ∃ p : I → Polynomial F,
      (∀ i l,(p i).coeff l ∈ V) ∧ (∀ i,κ (p i) = λ₀ d * v i) := by
  obtain ⟨w,hw,he⟩ := basis (V:=V)
  have h' (i : I) := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show v i ∈ Submodule.span L (Set.range (lifted H ∘ w)) by
      rw [Set.range_comp,←h.span,he];exact hv i)
  choose c hc using h'
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) (Function.uncurry c)
  refine ⟨ν d,hd,fun i => ∑ j, (p (i,j)).map (algebraMap E F)*C (w j),
    fun i l => ?_,fun i => ?_⟩
  · rw [finsetSum_coeff]
    refine V.sum_mem fun j _ => ?_
    rw [coeff_mul_C,coeff_map,←Algebra.smul_def]
    exact V.smul_mem _ (by rw [←he];exact Submodule.subset_span ⟨_,rfl⟩)
  · rw [map_sum,←hc i,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
    rfl
include h in
theorem polynomial_mem {p : Polynomial F} (hp : ∀ i,p.coeff i ∈ V) :
    κ p ∈ stretch L H V := by
  have hX : κ Polynomial.X = λ₀ (ν Polynomial.X) := by rw [h,map_X]
  rw [p.as_sum_range,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end Fresh
end Dew71
end
end

/- AtlasDewFiberBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u : H}
theorem table_finite (E : Type) [Field E] [Algebra E F]
    (A B : Polynomial F) (n : ℕ) : FiniteDimensional E ↥((tableSpace E A B)^n : Submodule E F) := by
  rw [tableSpace,Submodule.span_pow]
  refine FiniteDimensional.span_of_finite E ?_
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
include h in
theorem leading (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B) (hb : B ≠ 0)
    (hu : κ B*u = κ A) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ m : ℕ, ∀ v : ℕ → H,
      (∀ i ≤ m,v i ∈ stretch L H ((tableSpace E A B)^(n+1))) →
      (∑ i ∈ range (m+1),v i*u^i) = 0 →
      ∃ z ∈ stretch L H ((tableSpace E A B)^n), v m = κ B * z := by
  obtain ⟨l,hl⟩ := fiber_divide h1
  refine ⟨l,fun n hn m v hv he => ?_⟩
  letI := table_finite E A B (n+1)
  obtain ⟨d,hd,p,hp,hp'⟩ := h.clear (v:=fun i : Fin (m+1) => v i)
    (fun i => hv i (Nat.lt_succ_iff.mp i.isLt))
  let P := ofFn (m+1) p
  have hm : P.natDegree < m+1 := ofFn_natDegree_lt (by omega) _
  have hv' : P.eval₂ κ u = 0 := by
    rw [eval₂_eq_sum_range' _ hm]
    have hs := congrArg (fun x => λ₀ d * x) he
    simp only [mul_sum,mul_zero] at hs
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hs
    rw [show P.coeff i = p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
      hp',mul_assoc]
  have hc (i j : ℕ) : (P.coeff i).coeff j ∈ (tableSpace E A B)^(n+1) := by
    by_cases hi : i < m+1
    · rw [show P.coeff i = p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
      exact hp _ _
    rw [coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
    exact zero_mem _
  obtain ⟨Q,hQ⟩ := line_factor hab hb hu hv'
  rw [hQ] at hc hm
  obtain ⟨R,hR,hr⟩ := line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
  rw [←hQ,show P.coeff m = p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
  have hs : κ (p ⟨m,Nat.lt_succ_self m⟩) = λ₀ d*v m := hp' _
  rw [hr,map_mul] at hs
  refine ⟨d⁻¹ • κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
  rw [Algebra.smul_def,map_inv₀,mul_left_comm,hs,
    inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end Fresh
end Dew71
end
end

/- AtlasDewRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
def boost (x : F) (V : Submodule E F) : Submodule E F :=
  V.map (LinearMap.mul E F x)
theorem boost_iff : y ∈ boost x V ↔ ∃ z ∈ V, x*z = y := Iff.rfl
theorem boost_mem (x : F) (hy : y ∈ V) : x*y ∈ boost x V := boost_iff.mpr ⟨y,hy,rfl⟩
instance boost_finite [FiniteDimensional E V] : FiniteDimensional E (boost x V) := by
  unfold boost
  infer_instance
theorem boost_rank (hx : x ≠ 0) (V : Submodule E F) :
    finrank E (boost x V) = finrank E V := by
  exact (Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem boost_le [FiniteDimensional E V] (x : F) :
    finrank E (boost x V) ≤ finrank E V := by
  by_cases hx : x = 0
  · have hb : boost x V = ⊥ := by simp [boost,hx]
    rw [hb,finrank_bot]
    exact Nat.zero_le _
  exact le_of_eq (boost_rank hx V)
def runSpace (u : F) (V : Submodule E F) : ℕ → Submodule E F
  | 0 => ⊥
  | n+1 => runSpace u V n ⊔ boost (u^n) V
instance runSpace_finite [FiniteDimensional E V] : FiniteDimensional E (runSpace u V n) := by
  induction n with
  | zero => rw [runSpace];infer_instance
  | succ n ih => rw [runSpace];infer_instance
theorem runSpace_mono (u : F) (V : Submodule E F) : Monotone (runSpace u V) :=
  monotone_nat_of_le_succ fun i => by rw [runSpace];exact le_sup_left
theorem runSpace_term (hy : y ∈ V) (hi : i < n) : u^i*y ∈ runSpace u V n :=
  runSpace_mono u V hi (show u^i*y ∈ runSpace u V (i+1) by
    rw [runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))
theorem runSpace_base (u : F) (hy : y ∈ V) (hn : 0 < n) : y ∈ runSpace u V n := by
  simpa using runSpace_term (u:=u) hy hn
theorem runSpace_sum (hx : x ∈ runSpace u V n) :
    ∃ v : ℕ → F, (∀ i,v i ∈ V) ∧ ∑ i ∈ range n,v i*u^i = x := by
  induction n generalizing x with
  | zero =>
    rw [runSpace,Submodule.mem_bot] at hx
    exact ⟨fun _ => 0,fun _ => zero_mem _,by simp [hx]⟩
  | succ n ih =>
    rw [runSpace] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,rfl⟩ := boost_iff.mp hb
    obtain ⟨v,hv,he⟩ := ih ha
    refine ⟨fun i => if i=n then c else v i, fun i => by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
    dsimp only
    rw [sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne]
end Dew71
end
end

/- AtlasDewRamp71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {b : F}
def Leading (u b : F) (V W : Submodule E F) :=
  ∀ m : ℕ, ∀ v : ℕ → F, (∀ i ≤ m,v i ∈ V) →
    (∑ i ∈ range (m+1),v i*u^i) = 0 → ∃ z ∈ W,v m = b * z
theorem Leading.inter (h : Leading u b V W) (n : ℕ) :
    runSpace u V n ⊓ boost (u^n) V ≤ boost (u^n*b) W := by
  intro x hx
  obtain ⟨v,hv,he⟩ := runSpace_sum hx.1
  obtain ⟨y,hy,rfl⟩ := boost_iff.mp hx.2
  have hzero : (∑ i ∈ range (n+1),(if i=n then y else -v i)*u^i) = 0 := by
    rw [sum_range_succ,ite_eq_left rfl,mul_comm y]
    have hh : (∑ i ∈ range n,(if i=n then y else -v i)*u^i) =
        -∑ i ∈ range n,v i*u^i := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne,neg_mul]
    rw [hh,he,neg_add_cancel]
  obtain ⟨z,hz,hz'⟩ := h n (fun i => if i=n then y else -v i) (fun i _ => by split_ifs;exact hy;exact neg_mem (hv _)) hzero
  rw [ite_eq_left rfl] at hz'
  exact boost_iff.mpr ⟨z,hz,by rw [hz',mul_assoc]⟩
theorem Leading.rank [FiniteDimensional E V] [FiniteDimensional E W]
    (h : Leading u b V W) (hu : u ≠ 0) (n : ℕ) :
    n*finrank E V ≤ finrank E (runSpace u V n) + n*finrank E W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
    have hi := (Submodule.finrank_mono (h.inter n)).trans (boost_le _)
    rw [boost_rank (pow_ne_zero _ hu)] at hr
    rw [runSpace,Nat.succ_mul,Nat.succ_mul]
    omega
end Dew71
end
end

/- AtlasDewRunUpper71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
theorem runSpace_le (h : ∀ i < n, ∀ x ∈ V,u^i*x ∈ W) :
    runSpace u V n ≤ W := by
  induction n with
  | zero => rw [runSpace];exact bot_le
  | succ n ih =>
    rw [runSpace]
    refine sup_le (ih (fun i hi => h i (by omega))) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := boost_iff.mp ha
    exact h n (by omega) x hx
theorem runSpace_add (u : F) (V : Submodule E F) (m n : ℕ) :
    runSpace u V (m+n) ≤ runSpace u V m ⊔ boost (u^m) (runSpace u V n) := by
  apply runSpace_le
  intro i hi z hz
  by_cases h : i < m
  · exact Submodule.mem_sup_left (runSpace_term hz h)
  rw [←Nat.add_sub_of_le (not_lt.mp h), pow_add, mul_assoc]
  exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))
theorem runSpace_bound (u : F) (V : Submodule E F)
    [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m+n)) ≤ finrank E (runSpace u V m) + finrank E (runSpace u V n) := by
  have h := Submodule.finrank_mono (runSpace_add u V m n)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
    (boost (u^m) (runSpace u V n))
  have hi := boost_le (V:=runSpace u V n) (u^m)
  omega
theorem runSpace_mult (u : F) (V : Submodule E F) [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m*n)) ≤ m*finrank E (runSpace u V n) := by
  induction m with
  | zero => rw [zero_mul,runSpace,finrank_bot,zero_mul]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)
theorem runSpace_next (hx : x ∈ runSpace u V n) : u*x ∈ runSpace u V (n+1) := by
  obtain ⟨v,hv,rfl⟩ := runSpace_sum hx
  rw [mul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mul_comm (v i),←mul_assoc,←pow_succ']
  exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff (E : Type) [Field E] [Algebra E F] (u a : F) :=
  ∃ c d : E, a = algebraMap E F c + algebraMap E F d * u
theorem Aff.step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) :
    a*x ∈ runSpace u V (n+1) := by
  obtain ⟨c,d,rfl⟩ := h
  rw [add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
    (Submodule.smul_mem _ _ (runSpace_next hx))
theorem Aff.pow_step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) (m : ℕ) :
    a^m*x ∈ runSpace u V (n+m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact h.step ih
end Dew71
end
end

/- AtlasDewRunCompare71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {a b z : F} {D : Submodule E F}
theorem runSpace_boost (h : Aff E y a) (h' : Aff E y b) (hu : b*u = a)
    (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (n : ℕ) :
    boost (b^n*z) (runSpace u V n) ≤ runSpace y W (m+n) := by
  let P := (runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
  suffices hle : runSpace u V n ≤ P from Submodule.map_le_iff_le_comap.mpr hle
  apply runSpace_le
  intro i hi w hw
  change b^n*z*(u^i*w) ∈ runSpace y W (m+n)
  have h1 := h'.pow_step (h.pow_step (hv w hw) i) (n-i)
  rw [show m+i+(n-i) = m+n by omega,←hu,mul_pow] at h1
  rw [show b^n*z*(u^i*w) = b^(n-i)*(b^i*u^i*(z*w)) by
    rw [←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
    ring]
  exact h1
theorem natural_scale {d a b c : ℕ} (h : (c+1)*a ≤ c + (c+1)*b+(c+1)*d) :
    a ≤ b+d := by
  by_contra! ha
  have hi := Nat.mul_le_mul_left (c+1) ha
  rw [Nat.mul_succ,mul_add] at hi
  omega
theorem Leading.compare [FiniteDimensional E V] [FiniteDimensional E W]
    [FiniteDimensional E D] {g : F} (hp : Leading u g V D) (hu : u ≠ 0)
    (h : Aff E y a) (h' : Aff E y b) (hbu : b*u = a) (hb : b ≠ 0)
    (hz : z ≠ 0) (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (q : ℕ) :
    q*finrank E V ≤ finrank E (runSpace y W q) + q*finrank E D := by
  let c := finrank E (runSpace y W m)
  let n := (c+1)*q
  have hl := hp.rank hu n
  have hi := Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
  rw [boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
  have hh := (runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
  apply natural_scale (c:=c)
  rw [←mul_assoc,←mul_assoc (c+1) q]
  exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end Dew71
end
end

/- AtlasDewFree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b y : H}
include h in
theorem compare (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L y a) (h₂ : Aff L y b) (he : b*u = a) (hb' : b ≠ 0) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ W : Submodule L H, [FiniteDimensional L W] →
      ∀ (m q : ℕ) (z : H), z ≠ 0 →
      (∀ w ∈ (Submodule.span L (lifted H '' entries A B))^(n+1), z*w ∈ runSpace y W m) →
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤ finrank L (runSpace y W q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.leading h1 hab hb hu
  refine ⟨l,?_⟩
  intro n hn W _ m q z hz hv
  have hu' : u ≠ 0 := by
    intro h'
    rw [h',mul_zero] at hu
    exact (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
  letI := table_finite E A B n
  letI := table_finite E A B (n+1)
  letI := h.finite (V:=((tableSpace E A B)^n : Submodule E F))
  letI := h.finite (V:=((tableSpace E A B)^(n+1) : Submodule E F))
  have hp : Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
      (stretch L H ((tableSpace E A B)^n)) := hl n hn
  rw [←h.power] at hv
  have hh := hp.compare hu' h₁ h₂ he hb' hz hv q
  rw [h.rank,h.rank] at hh
  exact hh
end Fresh
end Dew71
end
end

/- AtlasDewImageSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem total_of_cap {b : ℕ} {σ : Type} {H : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) b H) : H.totalDegree ≤ b := by
  apply Finset.sup_le
  intro a ha
  change Finsupp.degree a ≤ _
  rw [Finsupp.degree_eq_weight_one]
  exact h a ha
def imageSpace (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) (m : ℕ) : Submodule E F where
  carrier := {x | Fits φ.toRingHom w m x}
  zero_mem' := Fits.zero
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,hp.add hq,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨MvPolynomial.C c * p,hp.scal c,by
      rw [map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem imageSpace_iff : x ∈ imageSpace φ w n ↔ Fits φ.toRingHom w n x := Iff.rfl
theorem imageSpace_mul (hx : x ∈ imageSpace φ w m) (hy : y ∈ imageSpace φ w n) :
    x*y ∈ imageSpace φ w (m+n) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_,hp.mul hq,map_mul _ _ _⟩
theorem imageSpace_mono (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) :
    Monotone (imageSpace φ w) := by
  rintro m n h _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.mono h,rfl⟩
def ordinaryMap (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F :=
  (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h => h)).toLinearMap.domRestrict _
theorem ordinary_range (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    imageSpace φ (fun _ => 1) m = LinearMap.range (ordinaryMap φ m) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hv
    exact ⟨p,WeightCap.of_total hp,rfl⟩
instance ordinary_finite [Finite σ] :
    FiniteDimensional E (imageSpace φ (fun _ => 1) m) := by
  rw [ordinary_range]
  infer_instance
theorem ordinary_rank [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    finrank E (imageSpace φ (fun _ => 1) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) m := by
  rw [ordinary_range]
  exact LinearMap.finrank_range_le _
end Dew71
end
end

/- AtlasDewMultiply71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem product_tuple {s : Set F} (hx : x ∈ s^k) :
    ∃ y : Fin k → F, (∀ i,y i ∈ s) ∧ ∏ i,y i = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨fun _ => 1,fun i => Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := ih hb
    refine ⟨Fin.cons a v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hv i
    · rw [Fin.prod_univ_succ]
      simp
theorem block_span {s : Set F} {z : F}
    (h : ∀ y : Fin k → F, (∀ i,y i ∈ s) → z * ∏ i,y i ∈ imageSpace φ w q) :
    ∀ x ∈ (Submodule.span E s)^k,z*x ∈ imageSpace φ w q := by
  rw [Submodule.span_pow]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := product_tuple hx
    exact h _ hv
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add];exact add_mem ha hb
  | smul c _ _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ha
theorem block_iterate {V : Submodule E F} {z : F}
    (h : ∀ x ∈ V, z*x ∈ imageSpace φ w q) (n : ℕ) :
    ∀ x ∈ V^n,z^n*x ∈ imageSpace φ w (n*q) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,one_mul,zero_mul]
    rw [pow_zero] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    exact ⟨_,WeightCap.const c,φ.commutes c⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C:=fun x => z^(n+1)*x ∈ imageSpace φ w ((n+1)*q)) hx ?_ ?_
    · intro a ha b hb
      rw [Nat.succ_mul,pow_succ,mul_mul_mul_comm]
      exact imageSpace_mul (ih _ ha) (h _ hb)
    · intro a b ha hb;rw [mul_add];exact add_mem ha hb
theorem block_pad {V : Submodule E F} {z : F} (h1 : 1 ∈ V) (hk : 0 < k)
    (h : ∀ x ∈ V^k, z*x ∈ imageSpace φ w (k*q)) (hz : z ≠ 0) (n : ℕ) :
    ∃ v : F,v ≠ 0 ∧ ∀ x ∈ V^n,v*x ∈ imageSpace φ w ((n+k)*q) := by
  let j := n/k+1
  have hlo : n ≤ k*j := by
    have h' := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    rw [show j=n/k+1 from rfl,Nat.mul_succ]
    omega
  have hhi : j*k ≤ n+k := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨z^j,pow_ne_zero _ hz,fun x hx => ?_⟩
  have hb := block_iterate h j
  rw [←pow_mul,←mul_assoc] at hb
  exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))
end Dew71
end
end

/- AtlasDewJetRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem reduced_degree [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j) (a : σ →₀ ℕ) :
    (a.erase i).degree ≤ Finsupp.weight w a := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j=i
  · simp [h]
  rw [Finsupp.erase_ne h]
  exact Nat.mul_le_mul_left _ (hw _ h)
theorem run_monomial [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (a : σ →₀ ℕ) (c : E) (ha : Finsupp.weight w a ≤ q) (hi : a i < m) :
    φ (monomial a c) ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have h : φ (monomial (a.erase i) c) ∈ imageSpace φ (fun _ => 1) q := by
    exact ⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
      ((reduced_degree hw a).trans ha)),rfl⟩
  have hs := runSpace_term (u:=φ (MvPolynomial.X i)) h hi
  rwa [←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
    Finsupp.single_add_erase] at hs
theorem run_weighted [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (hx : x ∈ imageSpace φ w q) :
    ∃ m, x ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨(p.support.sup (fun a => a i))+1,?_⟩
  change φ p ∈ _
  conv_rhs => rw [as_sum p,map_sum]
  refine Submodule.sum_mem _ fun a ha => run_monomial hw a _ (hp a ha) ?_
  exact Nat.lt_succ_of_le (le_sup (f:=fun a => a i) ha)
theorem runSpace_common {V W : Submodule E F} [FiniteDimensional E V] {u : F}
    (h : ∀ y ∈ V, ∃ m,y ∈ runSpace u W m) :
    ∃ m, V ≤ runSpace u W m := by
  obtain ⟨v,hv,he⟩ := Fresh.basis (V:=V)
  choose m hm using fun j => h (v j) (by rw [←he];exact Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨univ.sup m,?_⟩
  conv_lhs => rw [←he]
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem run_weighted_uniform [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    {V : Submodule E F} [FiniteDimensional E V]
    (h : ∀ y ∈ V,x*y ∈ imageSpace φ w q) :
    ∃ m, ∀ y ∈ V,x*y ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have hc (z : F) (hz : z ∈ boost x V) :
      ∃ m, z ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
    obtain ⟨y,hy,rfl⟩ := boost_iff.mp hz
    exact run_weighted hw (h _ hy)
  obtain ⟨m,hm⟩ := runSpace_common hc
  exact ⟨m,fun _ hy => hm (boost_mem _ hy)⟩
theorem ordinary_run [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (i : σ) (q m : ℕ) :
    finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q) := by
  refine (Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
  refine runSpace_le fun j hj x hx => ?_
  have hx' : φ (MvPolynomial.X i)^j ∈ imageSpace φ (fun _ => 1) j := by
    rw [←map_pow]
    exact ⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
  exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)
end Dew71
end
end

/- AtlasDewFreeRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b : H}
  {σ : Type} [Fintype σ] {i : σ} {w : σ → ℕ}
  {φ : MvPolynomial σ L →ₐ[L] H} {k D : ℕ}
include h in
theorem upper (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L (φ (MvPolynomial.X i)) a) (h₂ : Aff L (φ (MvPolynomial.X i)) b)
    (he : b*u = a) (hb' : b ≠ 0)
    (hw : ∀ j,j ≠ i → 1 ≤ w j) (hk : 0 < k)
    (hblock : ∃ z : H, z ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ.toRingHom w (k*D)
        (z * ∏ i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))) :
    ∃ l : ℕ, ∀ n ≥ l,
      let q := (n+1+k)*D
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤
      MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.compare h1 hab ha hb hu h₁ h₂ he hb'
  let V := Submodule.span L (lifted H '' entries A B)
  have heV : V = stretch L H (tableSpace E A B) := (h.span _).symm
  have h1' : 1 ∈ V := by
    rw [heV]
    exact Submodule.subset_span ⟨1,h1,map_one _⟩
  obtain ⟨z,hz,hz'⟩ := hblock
  have hh : ∀ x ∈ V^k,z*x ∈ imageSpace φ w (k*D) := by
    apply block_span
    intro y hy
    have hi (i : Fin k) : ∃ t : Bool, ∃ j : ℕ,
        y i = (if t then A.map (lifted H) else B.map (lifted H)).coeff j := by
      obtain ⟨x,hx,he⟩ := hy i
      rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact ⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
      · exact ⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
    choose t j hej using hi
    simp_rw [hej]
    exact hz' t j
  refine ⟨l,fun n hn => ?_⟩
  let q := (n+1+k)*D
  have hfin := table_finite E A B (n+1)
  have hfin' : FiniteDimensional L ↥(V^(n+1) : Submodule L H) := by
    unfold V
    rw [←h.power]
    exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
  obtain ⟨r,hr,hr'⟩ := block_pad h1' hk hh hz (n+1)
  obtain ⟨m,hm⟩ := run_weighted_uniform hw hr'
  exact (hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)
end Fresh
end Dew71
end
end

/- AtlasDewIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}
variable {k D : ℕ} {b e : ℚ}
theorem cap_shift_monomial (d k : ℕ) (b : ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ P.coeff d ≤ b ∧
      ∀ n : ℕ,P.eval (n:ℚ) = b*((n:ℚ)+(k:ℚ))^d := by
  let P := taylor (k:ℚ) (monomial d b)
  refine ⟨P,?_,?_,fun n => ?_⟩
  · unfold P
    rw [natDegree_taylor,natDegree_monomial]
    split <;> omega
  · by_cases hb : b=0
    · simp [P,hb]
    have he := coeff_taylor_natDegree (k:ℚ) (monomial d b)
    rw [natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
    exact he.le
  · unfold P
    rw [taylor_eval,eval_monomial]
theorem cap_from_increment (hD : 0 < D)
    (h : ∃ l : ℕ,∀ n ≥ l, let m := (n+1+k)*D
        m*V (n+1) ≤ F (m+m)+m*V n)
    (hf : Cap F (d+1) c) (he : c < e)
    (hb : e*2^(d+1)*(D:ℚ)^d ≤ ((d+1:ℕ):ℚ)*b) :
    Cap V (d+1) b := by
  let U := fun n => V n - V (n-1)
  refine Dew71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
    (fun n => by unfold U;rw [Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
  obtain ⟨P,hP,hP',hp⟩ := cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
  refine ⟨P,hP,hP',?_⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hf.strict he)
  filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
  let m := (n+k)*D
  have hm : n ≤ m := (show n ≤ n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
  have hm' : 0 < m := by omega
  have hc : m*U n ≤ F (m+m) := by
    have hh := hl (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    change m*V n ≤ F (m+m)+m*V (n-1) at hh
    rw [show U n = V n - V (n-1) from rfl,Nat.mul_sub]
    omega
  rw [hp]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < m from by positivity)
  apply le_trans (show (m:ℚ)*U n ≤ F (m+m) from by exact_mod_cast hc)
  refine (ha _ (by omega : a ≤ m+m)).le.trans (le_of_eq ?_)
  unfold m
  push_cast
  rw [show (n+k : ℚ)*D+(n+k)*D = 2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
  ring
end Dew71
end
end

/- AtlasDewRatio71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
local notation "β₀" => algebraMap E H
theorem Fresh.lift_entry (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R : Polynomial K) :
    κ (R.map (ρ.comp ι)) = β₀ (eval 0 (translate ι (ν Polynomial.X) R)) := by
  have he := shifted_value β₀ ι (ν Polynomial.X) R
  rw [h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
  rw [←he]
  simpa only [map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem aff_ratio (p q r t : E) (a b z : H)
    (hm : ∀ c, z ≠ β₀ c) (hp : p*q-r*t ≠ 0) (hb : b ≠ 0)
    (he : β₀ p*a + β₀ t*b = z*(β₀ r*a + β₀ q*b)) :
    ∃ x y : H,Aff E z x ∧ Aff E z y ∧ y*(a/b)=x ∧ y ≠ 0 := by
  refine ⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
  · rw [map_neg];ring
  · rw [map_neg];ring
  · rw [←mul_div_assoc,div_eq_iff hb]
    linear_combination he
  · intro hy
    by_cases hr : r=0
    · rw [hr,map_zero,mul_zero,sub_zero] at hy
      have h := (map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
      exact hp (by rw [h,hr,zero_mul,zero_mul,sub_zero])
    apply hm (p/r)
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
    exact (sub_eq_zero.mp hy).symm
theorem Reconstruction.ratio (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n) :
    ∃ x y : H,Aff E (θ (MvPolynomial.X M.value)) x ∧ Aff E (θ (MvPolynomial.X M.value)) y ∧
      y*(κ g.A/κ g.B) = x ∧ y ≠ 0 := by
  have hh : κ g.num = θ (MvPolynomial.X M.value)*κ g.den := by
    rw [hθ,div_mul_cancel₀ _ hQ]
  have hm := hg.moving
  rw [base_is] at hm
  unfold num den Duo.mixP Duo.mixQ at hh
  simp only [map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
  exact aff_ratio _ _ _ _ _ _ _ hm
    ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
    ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end Dew71
end
end

/- AtlasDewCoeffRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
def coeffRank (k : Type) [Field k] [Algebra k F] (A B : Polynomial F) (n : ℕ) :=
  Module.finrank k ↥((tableSpace k A B)^n : Submodule k F)
variable {e a : ℚ}
theorem Reconstruction.rank [Infinite E] (g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
    (hr : r.Valid b.d) (hk : l = 1000000) (hn : 2*r.x+l ≤ n)
    (hW : M.Small W s) (hw : ∀ j,j ≠ M.value → 1 ≤ W j) (hs : 0 < s)
    (hp : RingHom.ker θ.toRingHom = RingHom.ker φ)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  obtain ⟨x,y,hx,hy,hxy,hy'⟩ := g.ratio h hc hi hQ hθ hg
  have hu : κ g.B*(κ g.A / κ g.B) = κ g.A :=
    mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
  have h1 : 1 ∈ tableSpace k g.A g.B :=
    Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
  have hi' := h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
    (show 0 < l by omega) (hg.block hr hk g.upper hn hW)
  rw [hp] at hi'
  have hh : Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
      (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff := by
    rw [←hm]
    exact ⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
      fun _ h => h.ge⟩
  exact cap_from_increment (k:=l) (D:=65000*s) (by positivity) hi' hh he ha
end Dew71
end
end

/- AtlasDewFreshPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
open MvPolynomial
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
theorem prime_antichain (hg : G.IsPrime) (hp : G ≤ D) (hd : 0 < dim D)
    (h : dim G ≤ dim D) : G = D := by
  refine le_antisymm hp ?_
  intro a ha
  by_contra hn
  have h' : G ⊔ Ideal.span {a} ≤ D :=
    sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hd' : dim D ≤ dim G - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
  omega
theorem prime_first (hg : G.IsPrime) (hr : R ≠ 0) (hR : R ∈ G) : dim G ≤ 2 := by
  have he : dim (⊥ : Ideal (MvPolynomial Coord E)) = 3 := by
    rw [dim,natDegree_affineHilbertPolynomial_bot];simp
  have hp : (⊥ : Ideal (MvPolynomial Coord E)).IsPrime := Ideal.isPrime_bot
  have hh : (⊥ : Ideal (MvPolynomial Coord E)) ⊔ Ideal.span {R} ≤ G :=
    sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  have hd : dim G ≤ dim (⊥ : Ideal (MvPolynomial Coord E))-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
  omega
theorem prime_second (hr : Prime R) (hR : R ∈ G)
    (hs : S ∉ Ideal.span {R}) (hS : S ∈ G) : dim G ≤ 1 := by
  have hp := Ideal.isPrime_span_singleton_of_prime hr
  have hh : Ideal.span {R} ⊔ Ideal.span {S} ≤ G :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
      ((Ideal.span_singleton_le_iff_mem _).mpr hS)
  have hd : dim G ≤ dim (Ideal.span {R})-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
  have he := prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
  omega
end Dew71
end
end
