import ProximityPrize.SubmissionLower.P16Arc013
import Mathlib.RingTheory.Polynomial.Resultant.Basic

section PackP16SurfaceOrbit
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G A Z₀ : MvPolynomial Coord E} {i a : Coord}
  {d : Derivation ℤ E E} {n k : ℕ}

theorem orbit_lower (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : active F 2) (hm : F ∈ P) : dr d 1 (after 3) F ∈ P := by
  have he : (scalarMotion d R).differential d F =
      pderiv 3 R * (Implicit.delta d (after 3) R 3 F) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  have hu := ht F hm
  rw [he,Implicit.delta_formula,h.silent (by decide : (2:Coord) < 3),mul_zero,sub_zero] at hu
  exact (hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep

theorem advance {w : ℕ} (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : Law F i n w) (hm : F ∈ P) (hi : pderiv i F ∉ P) (hle : i ≤ 2) :
    ∃ g u, g ∈ P ∧ Law g 2 n u ∧ u-2 ≤ w-i.val ∧ pderiv 2 g ∉ P := by
  generalize he : 2-i.val = k
  induction k using Nat.strong_induction_on generalizing i F w with
  | ind k ih =>
    by_cases hi' : i = 2
    · subst i;exact ⟨F,w,hm,h,by omega,hi⟩
    let a : Coord := ⟨i.val+1,by omega⟩
    have ha : i.val+1 = a.val := rfl
    have hh := orbit_lower hP hsep ht (h.upper.weaken hle) hm
    have heq : dr d 1 (after 3) F = dr d 1 (after a) F := by
      rw [dr_apply,dr_apply]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      by_cases hm' : m ≤ i
      · simp only [after,dif_pos (show m < 3 by omega),dif_pos (show m < a by omega)]
      rw [h.upper.silent (by omega : i < m),mul_zero,mul_zero]
    rw [heq] at hh
    obtain ⟨g,u,hg,hl,he',hg'⟩ := ih (2-a.val) (by omega)
      (h.next (d:=d) (follows ha)) hh (by rwa [prolong_pd d h.upper ha]) (by omega) rfl
    exact ⟨g,u,hg,hl,by omega,hg'⟩

theorem parameter [CharP E 2130706433] (hp : P.IsPrime) (hs : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hm : F ∈ P) (hne : F ≠ 0) (hv : F.degreeOf 3 = 0)
    (hd : F.totalDegree < 2130706433) :
    ∃ g ∈ P, active g 2 ∧ pderiv 2 g ∉ P ∧ (pderiv 2 g).totalDegree ≤ F.totalDegree ∧
      weightedTotalDegree Fin.val (pderiv 2 g) ≤ weightedTotalDegree Fin.val F := by
  have hn := has_variable hp.ne_top hm hne
  let i := F.vars.max' hn
  have hi : i ∈ F.vars := max'_mem _ _
  have hl : i ≤ 2 := by
    by_contra h
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw [show i = 3 by omega,hv])
  have hq : Law F i F.totalDegree (weightedTotalDegree Fin.val F) :=
    ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h => le_max' _ _ h⟩
  obtain ⟨f,k,b,hf,hk,hw,hfp,hk'⟩ := hq.descend hi hd hp.ne_top hm
  obtain ⟨g,u,hg,hu,hl',hs'⟩ := advance hp hs ht hf hfp hk' (hk.trans hl)
  refine ⟨g,hg,hu.upper,hs',(ordinary_partial ..).trans ((Nat.sub_le _ _).trans hu.ordinary),?_⟩
  exact (Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))

theorem clear_top (ha : active A 2) (hz : active Z₀ 2) (G : MvPolynomial Coord E) :
    ∃ n q, active q 2 ∧ ∀ P : Ideal (MvPolynomial Coord E),
      Z₀ + MvPolynomial.X 3 * A ∈ P → Ideal.Quotient.mk P q =
        Ideal.Quotient.mk P (G * A^n) := by
  induction G using MvPolynomial.induction_on with
  | C x => exact ⟨0,C x,by simp [active],fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨i,a,ha',he⟩ := hf
    obtain ⟨j,b,hb',he'⟩ := hg
    refine ⟨i+j,a*A^j + b*A^i,?_,fun P h => ?_⟩
    · have hh := kept_iff.mpr ha
      exact kept_iff.mp (by simpa using
        ((kept_iff.mpr ha').mul (hh.pow j)).add ((kept_iff.mpr hb').mul (hh.pow i)))
    rw [map_add,map_mul,map_mul _ b,he P h,he' P h]
    simp only [map_add,map_mul,map_pow,pow_add];ring
  | mul_X f i hf =>
    obtain ⟨n,q,hq,he⟩ := hf
    by_cases hi : i = 3
    · subst i
      refine ⟨n+1,q*(-Z₀),kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hz).neg),fun P h => ?_⟩
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
      rw [map_mul,he P h,map_neg,←hh]
      simp only [pow_succ,map_mul];ring
    have hu : active (MvPolynomial.X i : MvPolynomial Coord E) 2 := by
      intro j hj
      simp only [vars_X,mem_singleton] at hj
      omega
    refine ⟨n,q*MvPolynomial.X i,kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hu)),fun P h => ?_⟩
    rw [map_mul,he P h,←map_mul,mul_right_comm]

theorem transfer (hp : P.IsPrime) (hj : J.IsPrime)
    (hs : pderiv 3 R ∉ P) (hs' : pderiv 3 R ∉ J)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (ht' : Tangent ((scalarMotion d R).differential d) J)
    (he : Projection.base P = Projection.base J) (hf : F ∈ P)
    (hu : active F 2) (hv : pderiv 2 F ∉ P) : J ≤ P := by
  have iff₀ (G : MvPolynomial Coord E) (hg : active G 2) : G ∈ P ↔ G ∈ J := by
    conv_lhs => rw [←Projection.back hg]
    change Projection.sectionAt 0 G ∈ Projection.base P ↔ _
    rw [he]
    change Projection.lower E (Projection.sectionAt 0 G) ∈ J ↔ _
    rw [Projection.back hg]
  have h := orbit_lower hp hs ht hu hf
  have h' := orbit_lower hj hs' ht' hu ((iff₀ F hu).mp hf)
  rw [prolong d F (by rfl : (2:Coord).val+1=(3:Coord).val)] at h h'
  intro g hg
  obtain ⟨n,q,hq,he⟩ := clear_top (active_pd (j:=2) hu) (active.shifted (d:=d) hu) g
  have hjq : q ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
  have hpq := (iff₀ q hq).mpr hjq
  have hh := Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
  exact (hp.mem_or_mem hh).resolve_right fun e => hv (hp.mem_of_pow_mem _ e)
end Pine71.Trace
end
end PackP16SurfaceOrbit

section PackP16SurfaceElim
set_option linter.all false
set_option Elab.async false

section UnitSurfaceElim
set_option autoImplicit false
set_option linter.unusedSectionVars false
-- Last-coordinate chart and elimination identity adapted from Atlas71.Last.
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Shadow
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
def roll (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq (f : A) : roll k n f = finSuccEquiv k n (rename (finRotate (n+1)) f) := rfl
theorem shift_rotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem roll_degree (f : A) : (roll k n f).natDegree = degreeOf (Fin.last n) f := by
  rw [roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
    (finRotate (n+1)).injective]
theorem roll_rename (f : B) : roll k n (rename Fin.castSucc f) = Polynomial.C f := by
  let h : B →ₐ[k] Polynomial B := (roll k n).toAlgHom.comp (rename Fin.castSucc)
  let h' : B →ₐ[k] Polynomial B := Polynomial.CAlgHom
  have he : h = h' := by
    ext i : 1
    change roll k n (rename Fin.castSucc (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i)
    rw [roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
  exact AlgHom.congr_fun he f
theorem roll_support {d : Fin n →₀ ℕ}
    (h : d ∈ ((roll k n F).coeff i).support) :
    ∃ m ∈ F.support, ∀ j : Fin n, d j = m j.castSucc := by
  rw [roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
    (finRotate (n+1)).injective] at h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  refine ⟨m,hm,fun j => ?_⟩
  have hv := Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
  rw [he,shift_rotate,Finsupp.cons_succ] at hv
  exact hv
theorem eliminate (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F) {G : A} (h : G ∈ P) :
    (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
      P.comap (rename Fin.castSucc : B →ₐ[k] A) := by
  have hn : (roll k n F).natDegree ≠ 0 := by rw [roll_degree];exact hg.ne'
  obtain ⟨p,q,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
    le_rfl le_rfl (.inl hn)
  rw [←roll_rename] at he
  have he' := congrArg (roll k n).symm he
  rw [map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply] at he'
  rw [Ideal.mem_comap,←he']
  exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
open Koala73.Geometry
theorem exact_elim (hf : Prime F) (hg : 0 < degreeOf (Fin.last n) F) {G : A}
    (hh : G ∉ Ideal.span {F}) :
    (roll k n F).resultant (roll k n G) ≠ 0 := by
  let ρ := algebraMap B (FractionRing B)
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have hr : Irreducible (roll k n F) := (MulEquiv.irreducible_iff (roll k n).toMulEquiv).mpr hf.irreducible
  have hm := hr.isPrimitive (by rw [roll_degree];exact hg.ne')
  have h₁ : Irreducible (Polynomial.map ρ (roll k n F)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hr
  have h₂ : IsCoprime (Polynomial.map ρ (roll k n F)) (Polynomial.map ρ (roll k n G)) := by
    apply h₁.coprime_iff_not_dvd.mpr
    intro h
    have hv := hm.dvd_of_fraction_map_dvd_fraction_map h
    apply hh
    rw [Ideal.mem_span_singleton]
    simpa using map_dvd (roll k n).symm hv
  have he := Polynomial.resultant_ne_zero _ _ h₂
  rw [Polynomial.natDegree_map_eq_of_injective inj,Polynomial.natDegree_map_eq_of_injective inj,
    Polynomial.resultant_map_map] at he
  exact fun h => he (by rw [h,map_zero])

theorem price {a b : ℕ} {w : Fin n → ℕ} {p q : Polynomial B}
    (hp : ∀ i,WeightCap w a (p.coeff i)) (hq : ∀ i,WeightCap w b (q.coeff i)) :
    WeightCap w (p.natDegree*b+q.natDegree*a) (p.resultant q) := by
  let d := p.natDegree
  let e := q.natDegree
  let t : Fin (d+e) → ℕ := Fin.addCases (fun _ : Fin d => b) (fun _ : Fin e => a)
  have hb : p.natDegree*b+q.natDegree*a = ∑ j,t j := by
    rw [Fin.sum_univ_add t]
    simp [t,d,e]
  rw [hb,Polynomial.resultant,Matrix.det_apply]
  apply WeightCap.sum
  intro σ _
  have hu : WeightCap w (∑ j,t j) (∏ j, p.sylvester q d e (σ j) j) := by
    apply WeightCap.prod (g:=t)
    intro j _
    induction j using Fin.addCases with
    | left l =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,t]
      split
      · exact hq _
      exact WeightCap.zero
    | right l =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,t]
      split
      · exact hp _
      exact WeightCap.zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh
  · simpa [hh] using hu
  simpa [hh] using hu.neg

theorem roll_cap {a : ℕ} {w : Fin (n+1) → ℕ} (h : WeightCap w a F) (j : ℕ) :
    WeightCap (fun m : Fin n => w m.castSucc) a ((roll k n F).coeff j) := by
  intro d hd
  obtain ⟨m,hm,he⟩ := roll_support hd
  refine le_trans ?_ (h m hm)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
  simp only [he]
  exact Nat.le_add_right ..

theorem order_cap {a : ℕ} {w : Fin (n+1) → ℕ} (h : WeightCap w a F) :
    (roll k n F).natDegree * w (Fin.last n) ≤ a := by
  rw [roll_degree]
  by_cases ht : w (Fin.last n) = 0
  · simp [ht]
  rw [←Nat.le_div_iff_mul_le (by omega)]
  apply degreeOf_le_iff.mpr
  intro m hm
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine le_trans ?_ (h m hm)
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
  exact Nat.le_add_left ..
end Pine71.Shadow
end
end
end UnitSurfaceElim

section UnitSurfaceShadow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem plane_eq {I : Ideal (MvPolynomial (Fin 3) E)} {H : MvPolynomial (Fin 3) E}
    (hd : dim I = 2) (h : Prime H) (hm : H ∈ I) : Ideal.span {H} = I := by
  have hi := Ideal.isPrime_span_singleton_of_prime h
  have hdim := natDegree_affineHilbertPolynomial_span_singleton_add_one h.ne_zero hi.ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hdim
  have he : dim (Ideal.span {H}) = 2 := Nat.succ.inj hdim
  have hl := (Ideal.span_singleton_le_iff_mem I).mpr hm
  refine le_antisymm hl ?_
  intro g hg
  by_contra hn
  have hu := sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have hx := (natDegree_affineHilbertPolynomial_le_of_le hu).trans (cut_drop hi hn)
  change dim I ≤ dim (Ideal.span {H})-1 at hx
  omega

theorem remove {I : Ideal (MvPolynomial (Fin 3) E)} (hi : I.IsPrime) (hd : dim I = 2)
    {H : MvPolynomial (Fin 3) E} (hn : H ≠ 0) :
    ∃ L, L ∣ H ∧ L ∉ I ∧ ∀ J : Ideal (MvPolynomial (Fin 3) E), J.IsPrime → dim J = 2 →
      H ∈ J → L ∉ J → I = J := by
  induction H using WellFounded.induction (measure totalDegree).wf with
  | h H ih =>
    by_cases hh : H ∈ I
    · obtain ⟨f,hf,hp,g,rfl⟩ := prime_at hi hh hn
      have hne := right_ne_zero_of_mul hn
      have hpos : 0 < f.totalDegree := by
        by_contra! he
        have hu : f.vars = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact mem_vars_iff_degreeOf_ne_zero.mp hi
            (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree ..).trans he))
        have he' := vars_eq_empty_iff_eq_C.mp hu
        have hne : f.coeff 0 ≠ 0 := fun h => hp.ne_zero (he'.trans (by rw [h,map_zero]))
        apply hp.not_isUnit
        rw [he']
        exact (isUnit_iff_ne_zero.mpr hne).map _
      have hlt : g.totalDegree < (f*g).totalDegree := by
        rw [totalDegree_mul_of_isDomain hp.ne_zero hne];omega
      obtain ⟨L,hL,hL',he⟩ := ih g hlt hne
      refine ⟨L,dvd_mul_of_dvd_right hL _,hL',fun J hj hd' hfg hLJ => ?_⟩
      rcases hj.mem_or_mem hfg with h|h
      · exact (plane_eq hd hp hf).symm.trans (plane_eq hd' hp h)
      exact he _ hj hd' h hLJ
    exact ⟨H,dvd_refl _,hh,fun _ _ _ h h' => (h' h).elim⟩

theorem charge {w : Coord → ℕ} {a b k : ℕ} (hQ : WeightCap w a Q) (hF : WeightCap w b F)
    (hne : (roll E 3 Q).resultant (roll E 3 F) ≠ 0)
    {L : MvPolynomial (Fin 3) E} (hl : L ∣ (roll E 3 Q).resultant (roll E 3 F))
    (ht : (roll E 3 Q).natDegree*b + (roll E 3 F).natDegree*a ≤ k) :
    WeightCap w k (Projection.lower E L) := by
  have hc := price (roll_cap hQ) (roll_cap hF)
  let u := fun i : Fin 3 => w i.castSucc
  have hu : weightedTotalDegree u ((roll E 3 Q).resultant (roll E 3 F)) ≤ k :=
    Finset.sup_le_iff.mpr (hc.mono ht)
  have h₁ : WeightCap u k L := Finset.sup_le_iff.mp
    ((weightedTotalDegree_le_of_dvd u hl hne).trans hu)
  refine h₁.substitute (Projection.lower E).toRingHom ?_ ?_
  · intro c
    change WeightCap w 0 (rename Fin.castSucc (C (σ:=Fin 3) c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap w (w i.castSucc) (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw [rename_X];exact WeightCap.var _

theorem separate [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 96 ≤ s) (hmax : s ≤ 420) (hv : 96 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 2*(b-1) ≤ s) (hb' : b ≤ 210) (hw : w ≤ 90) (hws : 33*v ≤ 20*s+19) (hwv : 2*(w-3)+1 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7652) (hfw : WeightCap Fin.val 3284 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 1380 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1380 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 1380*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Pine71.Shadow
end
end UnitSurfaceShadow

section UnitSlateord7_5
-- SweepShadow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

def tariffLimit (cut : Bool) := if cut then 65 else 1510

theorem split_wide [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 25 ≤ s) (hmax : s ≤ 494) (hv : 25 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 2*(b-1) ≤ s) (hb' : b ≤ 248) (hw : w ≤ 107) (hws : 33*v ≤ 20*s+19) (hwv : 2*(w-3)+1 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7652) (hfw : WeightCap Fin.val 3284 F)
    {cut : Bool} (hcut : cut → 125 ≤ v ∧ 338 ≤ s ∧ F.totalDegree ≤ 280 ∧ WeightCap Fin.val 119 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L (tariffLimit cut) ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) (tariffLimit cut) := by
    unfold tariffLimit
    split
    · rename_i hz
      obtain ⟨hv₁,hs₁,hF₁,hF₂⟩ := hcut hz
      have hf₃ := order_cap hF₂
      change (roll E 3 F).natDegree * 3 ≤ 119 at hf₃
      refine ⟨?_,?_⟩
      · rw [he.first]
        apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF₁) hn (dvd_refl _)
        have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 39 by omega)
        omega
      rw [he.second]
      apply charge hq' hF₂ hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 39 by omega)
      omega
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)

      by_cases hs₀ : s < 45
      · have : (roll E 3 Q).natDegree ≤ 5 := by omega
        omega
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ (tariffLimit cut)*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by have hm : tariffLimit cut ≤ 1510 := by unfold tariffLimit;split <;> omega
        have := Nat.mul_le_mul hm hmax
        omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Pine71.Shadow
end
end UnitSlateord7_5

section UnitSurfaceCancel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open Polynomial
open scoped Classical
variable {E R : Type} [Field E] [CommRing R] [Nontrivial R] [Algebra E R] {S : Subalgebra E R}
  {P : Ideal R} {x : R} {A B : Derivation ℤ R R}

private theorem drop_term {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L} {n : ℕ}
    (hn : 0 < n) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) : (p-q).natDegree < n := by
  suffices hh : (p-q).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  rcases eq_or_ne n i with rfl|h
  · exact hc
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

private theorem pseudo_drop {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L}
    (h : p.natDegree ≤ q.natDegree) (hn : 0 < q.natDegree) :
    (C p.leadingCoeff*q - C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
      q.natDegree := by
  apply drop_term hn (natDegree_C_mul_le _ _)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
  · rw [coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
      Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
  rw [natDegree_X_pow];omega

private theorem erase_drop {L : Type} [CommRing L] [Nontrivial L] {p : Polynomial L}
    (hn : 0 < p.natDegree) : (p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree < p.natDegree := by
  apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
  rw [coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]

theorem two_derivations (hp : P.IsPrime)
    (ha : ∀ y ∈ S, y ∈ P → A y ∈ P) (hb : ∀ y ∈ S, y ∈ P → B y ∈ P)
    (p q : Polynomial S) (hf : aeval x p ∈ P) (hg : aeval x q ∈ P) :
    A (aeval x p)*B (aeval x q) - A (aeval x q)*B (aeval x p) ∈ P := by
  let e : Polynomial S →ₐ[S] R := aeval x
  let φ := Ideal.Quotient.mk P
  have he (p : Polynomial S) : e (C p.leadingCoeff) ∈ S := by
    rw [show e = aeval x from rfl,aeval_C];exact p.leadingCoeff.property
  let good (p q : Polynomial S) := φ (A (e p))*φ (B (e q)) = φ (A (e q))*φ (B (e p))
  have hprod (D : Derivation ℤ R R) (v w : R) (hw : w ∈ P) :
      φ (D (v*w)) = φ v*φ (D w) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      show φ w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
  have aux (n : ℕ) (u v : Polynomial S) (hu : e u ∈ P) (hv : e v ∈ P)
      (hn : u.natDegree+v.natDegree ≤ n) : good u v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      have step (f g : Polynomial S) (hf : e f ∈ P) (hg : e g ∈ P)
          (hl : f.natDegree+g.natDegree ≤ n) (hle : f.natDegree ≤ g.natDegree) :
          good f g := by
        by_cases hf₀ : f.natDegree = 0
        · have hfs : e f ∈ S := by
            rw [eq_C_of_natDegree_eq_zero hf₀,show e = aeval x from rfl,aeval_C]
            exact (f.coeff 0).property
          unfold good
          rw [show φ (A (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
              show φ (B (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
              zero_mul,mul_zero]
        let c := C f.leadingCoeff
        by_cases hlead : e c ∈ P
        · let f' := f-c*Polynomial.X^f.natDegree
          have hdeg : f'.natDegree < f.natDegree := erase_drop (by omega)
          have hf' : e f' ∈ P := by
            unfold f'
            rw [map_sub,map_mul]
            exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
          have hh := ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
          have heq (D : Derivation ℤ R R) (hD : D (e c) ∈ P) :
              φ (D (e f')) = φ (D (e f)) := by
            unfold f'
            rw [map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
              show φ (D (e c)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
          unfold good at hh ⊢
          rwa [heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
        let b := C g.leadingCoeff * Polynomial.X^(g.natDegree-f.natDegree)
        let g' := c*g-b*f
        have hdeg : g'.natDegree < g.natDegree := by
          unfold g' b c
          rw [mul_assoc,mul_comm (Polynomial.X^_) f]
          exact pseudo_drop hle (by omega)
        have hg' : e g' ∈ P := by
          unfold g'
          rw [map_sub,map_mul,map_mul]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
        have hh := ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
        have heq (D : Derivation ℤ R R) :
            φ (D (e g')) = φ (e c)*φ (D (e g)) - φ (e b)*φ (D (e f)) := by
          unfold g'
          rw [map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
        unfold good at hh ⊢
        rw [heq A,heq B] at hh
        have hn : φ (e c) ≠ 0 := fun h => hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
        haveI := hp
        apply mul_left_cancel₀ hn
        linear_combination hh
      rcases le_total u.natDegree v.natDegree with h|h
      · exact step u v hu hv hn h
      exact (step v u hv hu (by omega) h).symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_mul,sub_eq_zero]
  exact aux _ p q hf hg le_rfl

end Pine71.Trace
end
end UnitSurfaceCancel

section UnitSurfaceLift
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem present (h : G ∈ supported E (insert i w)) :
    ∃ p : Polynomial (supported E w), Polynomial.aeval (MvPolynomial.X i) p = G := by
  rw [supported_eq_adjoin_X,Set.image_insert_eq] at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    have hy' : y ∈ supported E w := Algebra.subset_adjoin hy
    exact ⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
  | algebraMap a =>
    exact ⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
  | add x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add ..⟩
  | mul x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p*q,map_mul ..⟩

theorem insert_variable (hp : P.IsPrime)
    (hw : ∀ g ∈ supported E w, g ∈ P → D g ∈ P)
    (hi : i ∉ w) (hf : F ∈ supported E (insert i w))
    (hfp : F ∈ P) (hfa : pderiv i F ∉ P) (hfd : D F ∈ P) :
    ∀ g ∈ supported E (insert i w), g ∈ P → D g ∈ P := by
  intro g hg hgp
  let A := Derivation.restrictScalars ℤ (pderiv i : Derivation E (MvPolynomial Coord E) _)
  have ha : ∀ y ∈ supported E w, y ∈ P → A y ∈ P := by
    intro y hy _
    change pderiv i y ∈ P
    rw [pderiv_eq_zero_of_notMem_vars (fun h => hi (mem_supported.mp hy h))]
    exact Ideal.zero_mem _
  obtain ⟨p,rfl⟩ := present hf
  obtain ⟨q,rfl⟩ := present hg
  have hu := two_derivations hp ha hw p q hfp hgp
  have hh := Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
  rw [sub_add_cancel] at hh
  exact (hp.mem_or_mem hh).resolve_left hfa

theorem base_vanish (hp : P.IsPrime) {x y : Coord → E} (hx : x ∈ zeroLocus E P)
    (hy : y ∈ zeroLocus E P) (hne : x 0 ≠ y 0)
    (h : G ∈ supported E {0}) (hg : G ∈ P) : G = 0 := by
  have h₀ : MvPolynomial.X 0 - MvPolynomial.C (x 0) ∉ P := by
    intro hm
    have hh := hy _ hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
    exact hne hh.symm
  have he : ∀ i ∈ G.vars, i = 0 := fun _ hi => mem_supported.mp h hi
  rw [←diagonal_only he] at hg ⊢
  generalize diagonal G = p at hg ⊢
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hzero : p = 0
    · rw [hzero,map_zero]
    have hval := hx _ hg
    have hc : (aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
        Polynomial.aeval (x 0) := by ext; simp
    have he' : Polynomial.eval (x 0) p = 0 := by
      rw [←Polynomial.coe_aeval_eq_eval,←hc];exact hval
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr he'
    have hne' : q ≠ 0 := fun h => hzero (by rw [hq,h,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
    rw [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
    rw [ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Pine71.Trace
end
end UnitSurfaceLift

section UnitSurfaceSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem on_pair (hp : P.IsPrime) (hd : dim P = 1) {x : Coord → E} (hx : x ∈ zeroLocus E P)
    (hz : affineDegree P ≤ 40000) (hi : i ≠ 0) :
    ∃ G ∈ P, G ∈ supported E {i,0} ∧ G ≠ 0 ∧ G.totalDegree ≤ 80000 := by
  let a : Fin 2 → Coord := ![i,0]
  have hinj : Function.Injective a := by
    intro u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hi he).elim
    · exact (hi he.symm).elim
    · rfl
  let L := rename (R:=E) a
  let f := Ideal.quotientMapₐ P L (bot_le : (⊥ : Ideal (MvPolynomial (Fin 2) E)) ≤ P.comap L)
  let V := quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
  let g := f.toLinearMap.domRestrict V
  have hr : LinearMap.range g ≤ quotientDegreeLE P 80000 := by
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
    exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
  have hn : ¬ Function.Injective g := by
    intro h'
    have hb : affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
        affineHilbertFunction P 80000 :=
      LinearMap.finrank_le_finrank_of_injective
        (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v => hr ⟨v,rfl⟩))
        (fun _ _ hh => h' (congrArg Subtype.val hh))
    have he := curve_section_bound hp hd hx 80000
    rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at hz
    rw [affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
    have ht : (3200120001:ℚ) ≤ affineHilbertFunction P 80000 := by exact_mod_cast hb
    norm_num [Nat.factorial] at hz he
    linarith only [ht,he,hz]
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨q,hq⟩,he,hn⟩ := hn
  obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
  refine ⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
    (totalDegree_rename_le a p).trans hp'⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp (vars_rename a p hz)
    fin_cases k <;> simp [a]
  · intro hh
    have h₀ := (map_eq_zero_iff _ (rename_injective a hinj)).mp hh
    exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p = 0 by rw [h₀,map_zero]))

theorem pair_rel [CharP E 2130706433] (hp : P.IsPrime)
    {x y : Coord → E} (hx : x ∈ zeroLocus E P) (hy : y ∈ zeroLocus E P)
    (hne : x 0 ≠ y 0) (h : G ∈ supported E {i,0}) (hg : G ∈ P)
    (h₀ : G ≠ 0) (hd : G.totalDegree ≤ 80000) :
    ∃ F ∈ P, F ∈ supported E {i,0} ∧ F.totalDegree ≤ 80000 ∧ pderiv i F ∉ P := by
  induction G using WellFounded.induction (measure totalDegree).wf with
  | h G ih =>
    by_cases hv : i ∈ G.vars
    · by_cases hl : pderiv i G ∈ P
      · have hne' := active_partial (show G.totalDegree < 2130706433 by omega) hv
        have hl' : pderiv i G ∈ supported E {i,0} :=
          mem_supported.mpr (fun _ hu => mem_supported.mp h (partial_vars hu))
        have ht : 0 < G.totalDegree := (Nat.pos_of_ne_zero
          (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
        have he := ordinary_partial G i
        exact ih _ (show (pderiv i G).totalDegree < G.totalDegree by omega)
          hl' hl hne' (by omega)
      exact ⟨G,hg,h,hd,hl⟩
    apply (h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
    intro k hk
    rcases mem_supported.mp h hk with rfl|hh
    · exact (hv hk).elim
    exact hh

theorem tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Pine71.Trace
end
end UnitSurfaceSmall

section UnitSurfaceRegular
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

variable {A : Ideal (MvPolynomial Coord E)} {x : Coord → E}

theorem linear_below (j : Coord) (h : ∀ i, i ≤ 2 → i ≠ j → offset x i ∈ A)
    (h₂ : (thick x 1)^2 ≤ A) (p : MvPolynomial (Fin 3) E) :
    Projection.lower E p-C (eval x (Projection.lower E p))-
      C (eval x (pderiv j (Projection.lower E p)))*offset x j ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Projection.lower]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
      add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,show Projection.lower E (MvPolynomial.X i) = MvPolynomial.X i.castSucc by
      simp [Projection.lower]]
    generalize Projection.lower E p = r at hp ⊢
    have hle : i.castSucc ≤ (2 : Coord) := by fin_cases i <;> decide
    generalize i.castSucc = k at hle ⊢
    have hx : offset x j * offset x k ∈ A := by
      apply h₂
      rw [sq]
      exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
    have h' : (r-C (eval x r))*MvPolynomial.X k -
        C (eval x (pderiv j r))*C (x k)*offset x j ∈ A := by
      have hh := Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
        (Ideal.mul_mem_left _ (C (eval x (pderiv j r))) hx)
      convert hh using 1
      unfold offset
      ring
    rw [map_mul,eval_X,map_mul,pderiv_mul]
    by_cases hi : k = j
    · subst k
      simpa only [pderiv_X_self,mul_one,map_add,map_mul,eval_X,
        add_mul,sub_mul] using (show
        r*MvPolynomial.X j-C (eval x r)*C (x j)-
          (C (eval x (pderiv j r))*C (x j)+C (eval x r))*offset x j ∈ A by
          convert h' using 1;unfold offset;ring)
    · rw [pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
      convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x r)) (h k hle hi)) using 1
      unfold offset
      ring

theorem regular_pair (hx : x ∈ zeroLocus E P)
    (hR : R ∈ P) (hr : eval x (pderiv 3 R) ≠ 0)
    (hf : F ∈ P) (ha : active F 2) (hs : eval x (pderiv 2 F) ≠ 0)
    (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ho : ∀ i : Fin 2,offset x i.castSucc.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x F = 0 := by rw [←aeval_eq_eval];exact hx F hf
  have he (i : Coord) (hi : i ≤ 2) (hn : i ≠ 2) : offset x i ∈ A := ho ⟨i.val,by omega⟩
  apply regular_point hx hR hr hp h₂
  intro i
  by_cases hi : i.castSucc = 2
  · rw [hi]
    have hl := linear_below 2 he h₂ (Projection.sectionAt 0 F)
    rw [Projection.back ha,hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hf) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 2 F))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  exact he i.castSucc (by fin_cases i <;> decide) hi

def lowShift (x : Fin 4 → E) : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 4) E :=
  aeval (fun i : Fin 2 => offset x i.castSucc.castSucc)
theorem lowShift_X (x : Fin 4 → E) (i : Fin 2) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc.castSucc := by simp [lowShift]
theorem low_nonzero (_hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) :
    ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have he : dim (P.comap (lowShift x)) ≤ dim P :=
    natDegree_affineHilbertPolynomial_le_of_injective (Ideal.quotientMapₐ P (lowShift x) le_rfl)
      Ideal.quotientMap_injective
  have hn : ¬ P.comap (lowShift x) ≤ ⊥ := by
    intro h
    rw [bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
    simp [hd] at he
  have hb : ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ lowShift x p ∈ P := by
    by_contra! h
    apply hn
    intro p hm
    rw [Ideal.mem_bot]
    exact by_contra fun hn' => h p hn' hm
  obtain ⟨p,hp',hm⟩ := hb
  refine ⟨p,hp',?_,hm⟩
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 2 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm

theorem regular_curve [Infinite E] (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hH : R ∈ P)
    (hs : eval x (pderiv 3 R) ≠ 0)
    (hf : F ∈ P) (ha : active F 2) (ht : eval x (pderiv 2 F) ≠ 0) : ∃ e,ReducedBy P x 1 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx
  obtain ⟨e,v,hv,hv',hl,hr⟩ := Pine71.initial_form hp' h0 1
  let D := thick x 1
  let z := offset x 1 * C ((v 1)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 2) := offset x i.castSucc.castSucc - z*C (v i)
  let L := [w 0]
  let B := cutList L
  have hw (i : Fin 2) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have hh : w 1 = 0 := by
        change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 1 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 2) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,bot_le⟩
  refine Pine71.remove_direction hz ?_ (Pine71.direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_pair hx hH hs hf ha ht (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)
end Pine71.Trace
end
end UnitSurfaceRegular

section UnitSurfaceRank
/- AsterScalarRank71 -/
section SurfaceRankProof
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

def Trace.Cut (k : Type) [Field k] [Algebra (Polynomial k) E]
    (D : Ideal (MvPolynomial Coord E)) (U : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E))
    (R : MvPolynomial Coord E) (m : ℕ) : Prop :=
  ∀ G : Ideal (MvPolynomial Coord E), G.IsPrime → G ≤ D →
    (∀ S ∈ D, ShortEq k S → S ∈ G) → R ∈ G → Tangent U G → dim G ≤ m+1

theorem Reconstruction.orbit_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hr.bounds.2.2.1
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 3 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
  intro p hp'
  rw [RingHom.mem_ker] at hp' ⊢
  rw [hor.coeff,hp',map_zero,mul_zero]

end Pine71
end
end SurfaceRankProof
end UnitSurfaceRank

section UnitSurfaceGuard
section SurfaceGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure Stable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) (limit : ℕ := 50000) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₁ : (scalarMotion d Q).Small B.S s
  speed₂ : (scalarMotion d Q).Small B.T v
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem Stable.reconstruct {limit : ℕ} (h : Stable P T basis ι u d j n r B l s v Q limit)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 49584) (hn₀ : 49000 ≤ limit) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₀ : 1 ≤ ((r.c+1:ℚ)/l)*((limit:ℚ)/l) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
    have hc := hr.bounds.2.2.2.1
    exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide : 49584*49584 ≤ 95000*49000).trans
      (Nat.mul_le_mul (by omega) hn₀))
  have hm := h.heavy.moving h₀ h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Pine71
end
end SurfaceGuardProof

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem scale_short (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Stable.closed {limit : ℕ} (h : Stable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
    (ht : 49000 ≤ limit)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) hl ht
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Pine71
end

end
end UnitSurfaceGuard

section UnitSurfacePersist
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 79256)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75298)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 438) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1610000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 210)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18818:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 3958*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75298*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D (3958*t) H :=
    h.still hfee ht' (by omega) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 8342*affineDegree G
  · exact h.tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 3958*t*8342 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((3958*t*8342:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((3958*t:ℕ):ℚ)*(8342*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Pine71
end
end UnitSurfacePersist

section UnitSurfaceCurve
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.closed (h : Trace B₀ D T j₀ l s v₀ 79256)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T v₀)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ 79256 from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) hv hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  linarith only [show 0 < L*(w:ℚ) by positivity]

end Pine71
end
end UnitSurfaceCurve

section UnitSurfaceCap
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

def Shadow.Isolated (d : Derivation ℤ E E) (G : Ideal (MvPolynomial Coord E))
    (R U V L : MvPolynomial Coord E) :=
  ∀ J : Ideal (MvPolynomial Coord E), J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
    Tangent ((scalarMotion d R).differential d) J → U ∈ J → V ∈ J → L ∉ J → J ≤ G

theorem Trace.cap [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 420)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1610000)
    (ht : Tangent ((scalarMotion d R).differential d) G)
    (h₁ : (scalarMotion d R).Small B₀.S s) (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 210)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : Shadow.Isolated d G R U V L)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 (79256/(l:ℚ)) := by
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ 79256 :=
    ⟨hprime,hdim,he,hj.inj,fun z hz => (mem_incident.mp hz).2,by simpa using hex⟩
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  obtain ⟨hc,hc'⟩ := h.long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv (by omega) hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hcheck
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  refine h.closed hj (hle hR) hrd hreg' h₂ hc' hc
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Pine71
end
end UnitSurfaceCap

section UnitSurfacePrices
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Pine71.Trace

theorem costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117790) (hm : r.surface ≤ 75298)
    (hprod : 79256*r.surface + (r.c+1)*1380 ≤ 6104000000) :
    ((r.c+1:ℚ)/l)*(50000/l) ≤ 6104000000/(l:ℚ)^2 ∧
    (79256/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*(1380/l) ≤ 6104000000/(l:ℚ)^2 ∧
    6104000000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ 6104500000/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 75298 := by exact_mod_cast hm
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · linarith only [hh]
  · exact_mod_cast hprod
  · linarith only [hh]

end Pine71.Trace
end
end UnitSurfacePrices

section UnitSurfaceBand
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 420)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 50000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hb' : b₀ ≤ 209) (hw : w₀ ≤ 90) (hws : 33*v₀ ≤ 20*s+19) (hwv : 2*(w₀-3)+1 ≤ v₀)
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7652) (hVw : WeightCap Fin.val 3284 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hLaw : Law R 3 b₀ w₁) (hw' : 2*(w₁-3)+1 ≤ v₀)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 ((6104000000/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117790 := by have := hr.tight;omega
  have h₁ : (scalarMotion d R).Small B₀.S s := by
    rw [he.first];exact hLaw.first he.ordinary hb
  have h₂ : (scalarMotion d R).Small B₀.T v₀ := by
    rw [he.second];exact hLaw.second hw'
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw hb hw' hjet.aligned hreg hR hR' (by omega) hU' hU (by omega) ⟨V,hV,hVd,hVz⟩
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
    exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.separate hh.prime hh.dim_eq hR hR' ht he hs hs' hv
    hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 1610000 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 209*7652 ≤ 1610000)
  have hpd := active_partial (hdeg.trans_lt (by decide : 209 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  have hyc := Trace.cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
    ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (costs (l:=l) hc hmax hr.joint_price).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  have hheavy : Heavy B₀ G Y₀ j₀ s v₀ l (79256/(l:ℚ)) r.surface :=
    ⟨hh.prime,hh.dim_eq,fun z hz => hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
      by positivity,hyc,hex⟩
  exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)

end Pine71
end
end UnitSurfaceBand
end PackP16SurfaceElim

section PackP16SurfaceReduced
set_option linter.all false
set_option Elab.async false

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem JetData.reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 420)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 209) (hw' : w₀ ≤ 90) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (6104500000/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.costs (l:=l) hc hmax hr.joint_price
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(50000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := ((hj.curve hu hi (by omega : b₀<2130706433) he hb hw hr
    (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : 6104000000/(l:ℚ)^2 ≤ 6104500000/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 50000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh₀.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hbase
  let S₀ := W₀.filter (fun z => eval (j₀ z) (pderiv 3 R) ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v₀ := by omega
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hh₁ : Heavy B₀ P S₀ j₀ s v₀ l C₀ 50000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (mem_filter.mp hz).2) hf hwt (hder.short hd' hU hu' (hu.ordinary.trans (by omega)))
    (hU.short hu' (hu.ordinary.trans (by omega))) hVk

end Pine71
end
end PackP16SurfaceReduced
